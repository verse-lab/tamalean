module

public import Tamalean.Test.Spthy.DHExponent
public import Tamalean.Examples.Minimal.Pattern
public import Tamalean.Engine.Tactics.LeafAutomation
public import Tamalean.Engine.Search.SolvedCheck
public import Tamalean.Core.Proof.Constraints.SortedClashSound
public import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Examples.Minimal.Pattern
meta import Tamalean.Engine.Tactics.LeafAutomation
meta import Tamalean.Engine.Search.SolvedCheck
meta import Tamalean.Core.Proof.Constraints.SortedClashSound
meta import Tamalean.Test.Reuse.Lemmas
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The variants of a term whose normal form a constraint asks for

Checker-level and search-level examples for
`Tamalean/Engine/Proof/Checker/DefVariants.lean`, on the registry of `spthy/dh_exponent.spthy`
(Tamarin's Diffie–Hellman theory under implicit pairing):

1. the cases of `Reduction.defVariants`, next to those of `Reduction.variants` on the same
   equation: the same variants and metavariables, the equation of the result with the
   metavariable in every case, and no definition; and what it rejects;
2. a fresh name defined as a tower of exponentiations over `'g'` (the end of a chain of
   deconstruction steps, equated with a fresh name): the definition the search evaluates, and its
   cases, each closed by a test the search has; and the sort condition on the tower itself
   (`Reduction.sortVariants`), as a source case leaves it;
3. an irreducible exponentiation whose base is defined as an exponentiation (an argument a split
   named): the same;
4. which terms the search evaluates (`evaluationMoves`);
5. a closed term sorted as the other kind of name (`sortConflict`);
6. the plan of a lemma that needs the move.

Each of the three leaves is also closed by the search's plan, which the kernel checks
(`certify_leaf`).  `Tamalean/Test/Spthy/DHExponent.lean` has the lemma of the last section.
-/

public section

namespace Tamalean.Test.Checker.DefVariants

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search
open Tamalean.Test.Spthy.DHExponent
open Tamalean.Test.Reuse.Lemmas (guardPlanSteps)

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

/-! ## 1. The cases -/

section Cases

/-- `exp(?0, ?1) = ?2`, with nothing known of the three, and an action of the context. -/
def openCtx : Ctx protocolSig := [eq (expP (mv 0) (mv 1)) (mv 2), isFresh 7]

/-- **The five cases of the definition of `?2`**: those of `variants (exp(?0, ?1)) ?2`
(`Test/Checker/Irreducible.lean`), each with the equation of its result with `?2`, the last too,
and each without the definition: `?2` is `?0`, `DH-neutral`, `?3`, the irreducible `exp(?3, ?6)`,
or the irreducible `exp(?0, ?1)`. -/
example :
    checkReduction registry openCtx (.defVariants ⟨2⟩ (expP (mv 0) (mv 1))) = some
      [ [eq (mv 1) oneP, eq (mv 0) (mv 2), isFresh 7],
        [eq (mv 0) neutralP, eq neutralP (mv 2), isFresh 7],
        [eq (mv 0) (expP (mv 8) (mv 9)), eq (multP (mv 1) (mv 9)) oneP,
          .irreducible (expP (mv 8) (mv 9)), eq (mv 8) (mv 2), isFresh 7],
        [eq (mv 0) (expP (mv 8) (mv 9)), eq (mv 11) (multP (mv 1) (mv 9)),
          .irreducible (expP (mv 8) (mv 9)), .irreducible (expP (mv 8) (mv 11)),
          eq (expP (mv 8) (mv 11)) (mv 2), isFresh 7],
        [.irreducible (expP (mv 0) (mv 1)), eq (expP (mv 0) (mv 1)) (mv 2), isFresh 7] ] := by
  decide

/-- `variants` on the same equation replaces it too: only the case where the application is
irreducible states it again, as the equation of its result with `?2`. -/
example :
    ((checkReduction registry openCtx (.variants (expP (mv 0) (mv 1)) (mv 2))).map
      (·.map (·.contains (eq (expP (mv 0) (mv 1)) (mv 2))))) =
        some [false, false, false, false, true] := by decide

/-- The definition may be recorded the other way round. -/
example :
    (checkReduction registry [eq (mv 2) (expP (mv 0) (mv 1))]
      (.defVariants ⟨2⟩ (expP (mv 0) (mv 1)))).map (·.map (·.length)) = some [2, 2, 4, 5, 2] := by
  decide

/-- **The sorts leave cases out**, as for `variants`: a public name as the base and a fresh
exponent leave the one case that the exponentiation is irreducible. -/
example :
    checkReduction registry [isFresh 1, eq (expP g (mv 1)) (mv 2)]
      (.defVariants ⟨2⟩ (expP g (mv 1)))
      = some [[.irreducible (expP g (mv 1)), eq (expP g (mv 1)) (mv 2), isFresh 1]] := by decide

/-- **The application is read after the context's definitions**: `?3` defined as `exp('g', ?1)`
next to `?2 = ?3`. -/
example :
    (checkReduction registry [isFresh 1, eq (mv 3) (mv 2), eq (mv 3) (expP g (mv 1))]
      (.defVariants ⟨2⟩ (mv 3))).map (·.length) = some 1 := by decide

/-- Rejected: the context does not record the equation.  It has it below a pair, where
`variants` takes it and `defVariants`, which replaces it, does not. -/
def below : Ctx protocolSig := [eq (pairP (expP (mv 0) (mv 1)) (mv 3)) (pairP (mv 2) (mv 4))]

example : checkReduction registry below (.defVariants ⟨2⟩ (expP (mv 0) (mv 1))) = none := by
  decide

example :
    (checkReduction registry below (.variants (expP (mv 0) (mv 1)) (mv 2))).map (·.length)
      = some 5 := by decide

/-- Rejected: the definition is no application of a symbol with a table. -/
example :
    checkReduction registry [eq (pairP (mv 0) (mv 1)) (mv 2)]
      (.defVariants ⟨2⟩ (pairP (mv 0) (mv 1))) = none := by decide

example :
    checkReduction registry [eq (multP (mv 0) (mv 1)) (mv 2)]
      (.defVariants ⟨2⟩ (multP (mv 0) (mv 1))) = none := by decide

/-- Rejected under a carrier with no table of variants (MinimalPSK's). -/
example :
    checkReduction Tamalean.Examples.Minimal.MinimalPSK.registry
      [Constraint.eqTerm (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)]
      (.defVariants ⟨1⟩ (Tamalean.Examples.Minimal.Pattern.mv 0)) = none := by decide

end Cases

/-! ## 2. A fresh name defined as a tower

After `Out('g'^~a)`, a chain that takes one deconstruction step of `exp` ends at `('g'^~a)^?y`,
and a rule that takes `Fr(~x)` equates its end with `~x`.  A tower over `'g'` normalizes to `'g'`
or to an exponentiation, never to a fresh name; the term has a variable, so no closer decides it
as it stands. -/

section Sorted

/-- `~0 = ('g'^~2)^?4`. -/
def tower : Ctx protocolSig :=
  [eq (expP (expP g (mv 2)) (mv 4)) (mv 0), isFresh 0, isFresh 2]

/-- No test of the search closes it, and its one move on an equation is the definition. -/
example : leafCloses registry tower = false := by decide

example :
    (evaluationMoves registry tower).map reductionTag = ["defVariants"] := by decide

/-- The moves on an equation the variants solve have nothing for it: its sides are one term
once the definition is substituted. -/
example : variantEquationMoves registry tower {} = [] := by decide

/-- The four cases: none where the base is `DH-neutral`, which the clash test tells apart from
`'g'^~2` (`GTermPattern.towerApart`). -/
def towerCases : List (Ctx protocolSig) :=
  (checkReduction registry tower (.defVariants ⟨0⟩ (expP (expP g (mv 2)) (mv 4)))).getD []

example : towerCases.length = 4 := by decide

/-- **The tower stays, or `exp(?5, ?4)` is irreducible**: closed as they stand.  The fresh name
is now equated with an irreducible exponentiation, where `variants` would leave it defined as the
tower. -/
example : (towerCases.map (leafCloses registry)) = [false, false, true, true] := by decide

/-- With `variants` the test on irreducible applications closes the last two cases too: the
equation of the result with `~0` replaces the one that defined `~0` as the tower. -/
example :
    ((checkReduction registry tower (.variants (expP (expP g (mv 2)) (mv 4)) (mv 0))).getD []).map
      (irreducibleClash registry) = [false, false, true, true] := by decide

/-- **The exponent is `one`, or the tower collapses**: the search goes on with the moves it
has (a substitution; the variants of `'g'^~2` and a decomposition), to a leaf where a fresh name
is an exponentiation of two names, or the public name `'g'`. -/
example : leafCloses registry [eq (expP g (mv 2)) (mv 0), isFresh 0, isFresh 2] = true := by
  decide

example : leafCloses registry [eq g (mv 0), isFresh 0] = true := by decide

/-- **The leaf, closed**: the search's plan, checked by the kernel, its leaves closed in Lean's
context or by a reflected closer. -/
example (dt : GDetailedTrace protocolSig) (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique)
    (hnonredundant : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    CtxRealized registry dt
      [eq (expP (expP g (mv 2)) (mv 4)) (mv 0), isFresh 0, isFresh 2] → False := by
  guard_plan_steps "defVariants"
  certify_leaf

/-- **The condition on the tower itself**, as a source case leaves it where it instantiates a
rule's fresh parameter: no equation, and the split of the sort condition. -/
def sortedTower : Ctx protocolSig :=
  [.termCondition (.isFresh (expP (expP g (mv 2)) (mv 4))), isFresh 2]

example : leafCloses registry sortedTower = false := by decide

example : (evaluationMoves registry sortedTower).map reductionTag = ["sortVariants"] := by decide

/-- Its four cases have the condition on the variant's result, and not on the tower: on `?5`
(with `?4 = one`), on `?5` (the base of `'g'^~2`), and on the irreducible `exp(?5, ?8)` and
`exp(?5, ?4)`; none on `DH-neutral`, which the clash test tells apart from `'g'^~2`. -/
example :
    ((checkReduction registry sortedTower
      (.sortVariants (.isFresh (expP (expP g (mv 2)) (mv 4))))).getD []).map
        (·.filter fun c => c matches .termCondition _)
      = [ [isFresh 5, isFresh 2],
          [isFresh 5, isFresh 2],
          [.termCondition (.isFresh (expP (mv 5) (mv 8))), isFresh 2],
          [.termCondition (.isFresh (expP (mv 5) (mv 4))), isFresh 2] ] := by decide

example (dt : GDetailedTrace protocolSig) (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique)
    (hnonredundant : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    CtxRealized registry dt sortedTower → False := by
  guard_plan_steps "sortVariants"
  certify_leaf

/-- Rejected: the context does not record the condition. -/
example :
    checkReduction registry [isFresh 2]
      (.sortVariants (.isFresh (expP (expP g (mv 2)) (mv 4)))) = none := by decide

/-- Rejected: the term is no application of a symbol with a table. -/
example :
    checkReduction registry [.termCondition (.isFresh (multP (mv 0) (mv 1)))]
      (.sortVariants (.isFresh (multP (mv 0) (mv 1)))) = none := by decide

end Sorted

/-! ## 3. An irreducible exponentiation over a base defined as one

A split on the variants of `exp(exp(exp('g', ~0), ~1), ?3)` names its base `?5`, whose instance
need not be a normal form, and its last case says that `exp(?5, ?6)` is irreducible.  The base
normalizes to an exponentiation over `'g'`, so the case has no solution.  The irreducibility test
reads the base normalized by the carrier (`rewritingVariant`, `rootNormal`): `'g'^(~0·~1)`, an
exponentiation normal at its root, under which the tower rewrites `exp(?5, ?6)`. -/

section Named

/-- `irreducible (exp(?5, ?6))` with `?5 = ('g'^~0)^~1`. -/
def named : Ctx protocolSig :=
  [.irreducible (expP (mv 5) (mv 6)), eq (expP (expP g (mv 0)) (mv 1)) (mv 5),
    isFresh 0, isFresh 1]

example : leafCloses registry named = true := by decide

example : (evaluationMoves registry named).map reductionTag = ["defVariants"] := by decide

/-- The three cases (a fresh exponent is not `one`, and the base `'g'^~0` is not `DH-neutral`, as
the clash test tells). -/
def namedCases : List (Ctx protocolSig) :=
  (checkReduction registry named (.defVariants ⟨5⟩ (expP (expP g (mv 0)) (mv 1)))).getD []

/-- **The tower stays, or `exp(?7, ~1)` is irreducible**: closed as they stand: `?5` is now
defined as an irreducible exponentiation, and an exponentiation over one is not irreducible
(`rewritingVariant`).  In the first case the tower collapses, and the search goes on with the
moves it has. -/
example : namedCases.map (leafCloses registry) = [false, true, true] := by decide

/-- With `variants`, as with `defVariants`, the equation of the result with `?5` replaces the one
that defined `?5` as the tower: the first case, where the tower collapses, is left to the search. -/
example :
    ((checkReduction registry named (.variants (expP (expP g (mv 0)) (mv 1)) (mv 5))).getD []).map
      (leafCloses registry) = [false, true, true] := by decide

/-- The search closes the leaf at once, by the irreducibility test, with no split. -/
example (dt : GDetailedTrace protocolSig) (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique)
    (hnonredundant : (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt) :
    CtxRealized registry dt named → False := by
  certify_leaf

end Named

/-! ## 4. Which terms the search evaluates -/

section Moves

/-- A definition no condition asks about is left alone: `?5` is neither sorted nor in an
irreducible pattern. -/
example :
    evaluationMoves registry [eq (expP (expP g (mv 0)) (mv 1)) (mv 5), isFresh 0, isFresh 1]
      = [] := by decide

/-- A definition by an irreducible application is evaluated. -/
example :
    evaluationMoves registry
      [.irreducible (expP g (mv 0)), eq (expP g (mv 0)) (mv 5), isFresh 5] = [] := by decide

/-- A product has no table. -/
example :
    evaluationMoves registry [eq (multP (mv 0) (mv 1)) (mv 5), isFresh 5] = [] := by decide

/-- A metavariable that a sorted one is renamed to is asked about too. -/
example :
    (evaluationMoves registry
      [eq (mv 6) (mv 5), eq (expP (expP g (mv 0)) (mv 1)) (mv 5), isFresh 6]).map reductionTag
      = ["defVariants"] := by decide

/-- A sorted metavariable whose definition is read off an equation between pairs is not evaluated:
the evaluation replaces an equation of the context as it stands, and there is none.  The search
decomposes the equation first (`argwiseEquationMoves`, below); with the definition's own equation
the evaluation is a move (the example above). -/
example :
    evaluationMoves registry
      [isFresh 0, eq (pairP (mv 0) (mv 1)) (pairP (expP g (mv 3)) (mv 4))] = [] := by decide

/-- Past the first step (a `last` constraint), the substitution makes such an equation from a
metavariable equated with two pairs: `isFresh(?0)`, `?5 = <?0, ?1>` and `?5 = <exp(?2, ?3), ?4>`
become `<exp(?2, ?3), ?1> = <?0, ?1>`.  **The search decomposes it** (`decomposeTermEq`, from
`equationMoves`), as Tamarin's equation store splits an equation between pairs after every
substitution; its case has `exp(?2, ?3) = ?0`, whose evaluation is then a move. -/
def pairsEquated : Ctx protocolSig :=
  [isFresh 0, eq (pairP (expP (mv 2) (mv 3)) (mv 1)) (pairP (mv 0) (mv 1)),
    eq (mv 5) (pairP (expP (mv 2) (mv 3)) (mv 1)), eq (mv 4) (mv 1), .last ⟨0⟩]

example : (equationMoves registry pairsEquated).map reductionTag = ["decomposeTermEq"] := by
  decide

/- From the start, the search substitutes twice, decomposes the equation between pairs, evaluates
the definition of `?0`, and reaches a leaf that passes the solved check: the leaf has a solution
(`?3 = one`, `?2` a fresh name), and the search no longer stops before it with no move. -/
#guard match synthPlanE registry {} 10 [isFresh 0, eq (mv 5) (pairP (mv 0) (mv 1)),
    eq (mv 5) (pairP (expP (mv 2) (mv 3)) (mv 4)), .last ⟨0⟩] with
  | .ok _ => false
  | .error ls => ls.any fun (l : OpenLeaf protocolSig) =>
      (acceptedMoves registry {} l.ctx l.memo l.next).isEmpty &&
      (SolvedForm.leafFailure registry {} [] l matches .ok none) &&
      (l.path.map fun (s : PathStep protocolSig) => reductionTag s.move).take 4 ==
        ["substitute", "substitute", "decomposeTermEq", "defVariants"]

/-- Past the first step, an equation between pairs that hides no definition the evaluation reads
is left as it is (`hidesDefinition`): the definitions read through it.  Here `?1` faces a public
name. -/
example :
    equationMoves registry [eq (pairP (mv 0) (mv 1)) (pairP (mv 2) g), .last ⟨0⟩] = [] := by
  decide

/-- Before the first step the decomposition is proposed as before; past it, an equation the
context has decomposed already is not proposed again. -/
example :
    (equationMoves registry [eq (pairP (mv 0) (mv 1)) (pairP (mv 2) (mv 3)), eq (mv 0) (mv 2),
      eq (mv 1) (mv 3), .last ⟨0⟩]) = [] := by decide

/- The same leaf with a normal-form condition on the sorted metavariable in front,
`irreducible (exp(?0, ?6))`: the check reports that condition first, reducible at the check's values
(`?0` is `exp(?2, ?3)` after the definitions).  The search decomposes the equation between pairs
and evaluates the definition of `?0` too, and reaches a leaf that passes the solved check (`?3 =
one`, `?2` a fresh name, `?6` other than `one`), where it stopped with no move before. -/
#guard match synthPlanE registry {} 10 [.irreducible (expP (mv 0) (mv 6)), isFresh 0,
    eq (mv 5) (pairP (mv 0) (mv 1)), eq (mv 5) (pairP (expP (mv 2) (mv 3)) (mv 4)), .last ⟨0⟩] with
  | .ok _ => false
  | .error ls => ls.any fun (l : OpenLeaf protocolSig) =>
      (acceptedMoves registry {} l.ctx l.memo l.next).isEmpty &&
      (SolvedForm.leafFailure registry {} [] l matches .ok none) &&
      (l.path.map fun (s : PathStep protocolSig) => reductionTag s.move).take 4 ==
        ["substitute", "substitute", "decomposeTermEq", "defVariants"]

/-- None under a carrier with no table of variants (MinimalPSK's). -/
example :
    evaluationMoves Tamalean.Examples.Minimal.MinimalPSK.registry
      [Constraint.eqTerm (Tamalean.Examples.Minimal.Pattern.mv 0)
        (Tamalean.Examples.Minimal.Pattern.mv 1)] = [] := by decide

end Moves

/-! ## 5. A closed term of the other sort -/

section Sorts

/-- A public name sorted fresh, and a fresh-sorted metavariable defined as one: no test of the
search closed these.  Lean's automation does. -/
def freshConst : Ctx protocolSig := [.termCondition (.isFresh g)]

example : sortConflict registry freshConst = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt freshConst → False := by
  grind_leaf

def freshDefined : Ctx protocolSig := [eq g (mv 0), isFresh 0]

example : sortConflict registry freshDefined = true := by decide

example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt freshDefined → False := by
  grind_leaf

/-- A public-sorted metavariable defined as a public name is none. -/
example : sortConflict registry [eq g (mv 0), .termCondition (.isConst (mv 0))] = false := by
  decide

/-- The test's soundness closes them too, the kernel evaluating it (`sortConflict_sound`), and a
metavariable sorted both fresh and public. -/
example (dt : GDetailedTrace protocolSig) : CtxRealized registry dt freshDefined → False :=
  sortConflict_sound registry freshDefined (by decide)

example (dt : GDetailedTrace protocolSig) :
    CtxRealized registry dt [isFresh 0, .termCondition (.isConst (mv 0))] → False :=
  sortConflict_sound registry _ (by decide)

end Sorts

/-! ## 6. End to end

The secrecy of a registered exponent (`spthy/dh_exponent.spthy`).  The plan `certify` finds used
to evaluate the definition of the fresh name as a tower (`defVariants`).  Now the fresh name the
chain from `'g'^~x` ends at, an exponentiation sorted fresh, is closed at once: no variant of the
exponentiation makes it a name (`variantSortClash` with `tableMayFresh`), with the model's source
table, which the frontend registers, and with the rules alone. -/

section RulesOnly

local instance (priority := high) :
    Refutation.Checker.DefaultGraphSourcesUnderCriteria registry := ⟨[]⟩

example : Lemmas.exponent_secret := by
  certify

end RulesOnly

example : Lemmas.exponent_secret := by
  certify

/-! ## The axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.checkDefVariantsReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkDefVariantsReduction_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkSortVariantsReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkSortVariantsReduction_sound

end Tamalean.Test.Checker.DefVariants
