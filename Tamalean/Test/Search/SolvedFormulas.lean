module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Search.SolvedCheckHarness
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Search.SolvedCheckHarness

/-!
# Formulas of a solved leaf and the built trace

Three models in the scope of the completeness statements, each with a false lemma (Tamarin 1.10.0
falsifies them) whose search reached a leaf that the solved check accepted, while the trace the
construction built from it did not realize it: a formula of the leaf was false on the trace.
`certify` stayed sound, since the witness check rejected the trace, but found no attack.  Every
solved leaf of the three now realizes its leaf, and `certify` reports each attack.  A fourth,
`SolvedTwoSends`, has a universal guarded by `K` and two receipts of one message, where the
construction could add a sending step the leaf does not record; it does not.  A fifth,
`SolvedGuardOrder`, has two true lemmas whose universals have an equation guard before the
equation guards that bind its sides.  While the saturation's matcher read the equation guards in
one pass, in order, `certify` ended at a solved leaf whose built trace falsified a universal; the
matcher now reads them in passes, and `certify` proves the lemmas with the equations in either
order.  A sixth, `SolvedEqChain`, has a true lemma whose universal has a time equality guard
between two slots that two equalities of the leaf make one class.  While the checker refuted such
a guard only where the leaf had that equality, `certify` with the fuel for three steps ended at a
solved leaf whose built trace falsified the universal; the checker now reads the classes of the
slots, and `certify` proves the lemma in three steps.

* **A universal whose guard's variable a definition fixes** (`SolvedUniversal`): the negation of
  the lemma has `∀#4. ¬Pa(?0) @ #4 ∨ #4 = #2 ∨ #4 = #3`, and a leaf had `?0 = 'c'` and three
  more steps of `P`, chased for the `S` that the two steps of `Q` take, which log `Pa('c')`.  The
  saturation bound the guard's free `?0` to itself, which does not match `Pa('c')`, so the check
  found the universal saturated, and the built trace had the five steps of `P`.  The saturation
  now binds a free variable of a guard to what the context's definitions resolve it to
  (`Search.saturationMove?`), so it takes the universal's instances at those steps.  Every
  solved leaf now realizes its leaf, and `certify` finds the attack that the model's comment
  names: two steps of `P` and one of `Q`, whose one `E('c')` stands for both `E` of the lemma.
* **The construction's public names, in a disequation** (`SolvedNames`): the rules mention every
  name the construction tried for one public variable (`A` to `Z`, `A1`), and `P0`; the
  construction fell back to `P` and the variable's number, `P0`, which the leaf's `?0 ≠ 'P0'`
  excludes.  This was where the gap `formulasLeft` failed, which is now proved
  and removed (`SolvedForm.SolvedBuilt.evalT_formulas`).
* **The construction's public names, in a universal** (`SolvedUniversalNames`).  The lemma
  `All x #i. Got(x) @ i ==> Ex #j. Got('P0') @ j` is false: one step of `Pub` at a name other than
  `'P0'` violates it.  The negation has `∀#1. ¬Got('P0') @ #1` and the observation `Got(?0)`,
  which the guard does not match, since `?0` has no definition, so the check finds the universal
  saturated.  The construction gave `?0` the name `P0`, as in `SolvedNames`, and the built trace
  falsified the universal.  This was where the gap on the universals failed, later
  `guardsMatched`, which is now proved and removed (`BuiltFromSolved.matchRead`).

The construction now gives the `i`-th public variable a leaf leaves open the `i`-th column name
followed by a prime: `A'`, `B'`, …, `Z'`, `AA'`, … (`SolvedForm.publicName`).  No quoted name of
Tamarin contains a prime, so the name is none the rules or the lemma mention, and the
construction does not test it against them.  In both models it gives `?0` the name `A'`: the step
of `Pub` at `A'` falsifies the lemma, and `certify` reports it.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Search.SolvedFormulas

tamarin_theory_file "../Spthy/spthy/solved_universal.spthy"
tamarin_theory_file "../Spthy/spthy/solved_names.spthy"
tamarin_theory_file "../Spthy/spthy/solved_universal_names.spthy"
tamarin_theory_file "../Spthy/spthy/solved_two_sends.spthy"
tamarin_theory_file "../Spthy/spthy/solved_guard_order.spthy"
tamarin_theory_file "../Spthy/spthy/solved_eq_chain.spthy"

namespace SolvedUniversal

/--
error: 4 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.third_producer := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. P: [] --[Pa($c)]-> [S($c)]
  1. Q: [S($c)] --[E($c)]-> []
  2. P: [] --[Pa($c)]-> [S($c)]
-/
#guard_msgs in
example : Lemmas.third_producer := by certify

end SolvedUniversal

namespace SolvedNames

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.only_p := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (1 steps; ~n is a fresh name, $c a public name):
  0. Pub: [] --[Got($A'), Cs($A, $B, $C, $D, $E, $F, $G, $H, $I, $J, $K, $L, $M, $N, $O, $P, $Q, $R, $S, $T, $U, $V, $W, $X, $Y, $Z, $A1, $P0, $P1, $P2, $P3)]-> []
-/
#guard_msgs in
example : Lemmas.only_p := by certify

end SolvedNames

namespace SolvedUniversalNames

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.some_p0 := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (1 steps; ~n is a fresh name, $c a public name):
  0. Pub: [] --[Got($A'), Cs($A, $B, $C, $D, $E, $F, $G, $H, $I, $J, $K, $L, $M, $N, $O, $P, $Q, $R, $S, $T, $U, $V, $W, $X, $Y, $Z, $A1, $P0)]-> []
-/
#guard_msgs in
example : Lemmas.some_p0 := by certify

end SolvedUniversalNames

namespace SolvedTwoSends

/-! A universal guarded by `K` holds on the built trace, with two receipts of one message: each
`In` premise has its own sending step in the leaf, which the construction places where the leaf
does, so no other step logs a `K` the guard could match.  The attack sends twice before the first
receipt. -/

/--
error: 1 open leaf
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
every solved leaf builds, checks, is non-redundant and realizes its leaf: yes; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.sent_between := by solved_table

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. gen_fresh: [Fr(~0)] --[KU(~0)]-> [KU(~0)]
  2. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
  3. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
  4. S: [In(~0)] --[Got(~0)]-> []
  5. S: [In(~0)] --[Got(~0)]-> []
-/
#guard_msgs in
example : Lemmas.sent_between := by certify

end SolvedTwoSends

namespace SolvedGuardOrder

/-! **Equation guards in either order.**  Each pair of lemmas states one true property, with the
equations of a universal's antecedent in two orders.  In the negation of `out_of_order` and of
`ex_out_of_order`, the universal `∀x y z #i. ¬B(x) @ #i ∨ y ≠ z ∨ y ≠ x ∨ z ≠ x ∨ …` is guarded
(`Search.guardedOf`): `B(x)` binds `x`, and the equations bind `y` and `z` in one pass, which
skips `y = z` while neither side is bound.  The saturation's matcher reads the equation guards in
passes (`Search.matchEqGuards`): the first pass leaves `y = z`, both of whose sides have a binder
that no guard before it binds, and binds `y` and `z` by the two equations after it; the second
pass reads `y = z`.  So the saturation takes the instance at `x = y = z = 'c'`, and `certify`
proves the lemmas in both orders.  While the matcher read the equation guards in one pass, in
order, it returned no match at `y = z`, and `certify` ended at a solved leaf whose built trace
falsified the universal; the lemmas are in the scope of the completeness statements, and this
was where the gap `guardsMatched` failed, which is now proved and removed
(`BuiltFromSolved.matchRead`). -/

example : Lemmas.in_order := by certify

example : Lemmas.out_of_order := by certify

example : Lemmas.ex_in_order := by certify

example : Lemmas.ex_out_of_order := by certify

end SolvedGuardOrder

namespace SolvedEqChain

/-! **A time equality guard that a chain of equalities refutes.**  The negation of `eq_chain` has
`A() @ #0`, the universal `∀#1. (¬B() @ #1 ∨ ¬(#0 = #1)) ∨ ⊥`, whose equality is a guard
(`Search.guardedOf`), and an existential whose opening adds `D() @ #3`, `C() @ #4`, `#3 = #4`
and `#4 = #0`.  The search solves `D() @ #3` by the step of `R`, which logs `B()` at `#3`, and the
instance of the universal at `#1 ↦ #3` has the guard `#0 = #3`, which the two equalities refute
(`Checker.refutedIn`, through `Checker.sameSlot`): no disjunct is left, and the branch closes.
While the checker refuted a time equality only where the leaf had that equality, the instance
kept `¬(#0 = #3)`, and the search found it of no use.  With the fuel for three steps, `certify`
ended at that leaf, which the solved check accepted (`A()` and `C()` are observed at the class of
the step of `R`, which logs them), and the trace built from it, one step of `R`, falsified the
universal: "the trace built from this leaf is no attack".  The lemma is in the scope of the
completeness statements, and this was where the gap `guardsMatched` failed, which
is now proved and removed (`BuiltFromSolved.matchRead`).  With more
fuel the search also solved `C() @ #4`, a slot the leaf equates with `#0` directly.  Tamarin
verifies the lemma: it substitutes the equalities. -/

/-- error: solved_table: the search finds a plan -/
#guard_msgs in
example : Lemmas.eq_chain := by solved_table 3

example : Lemmas.eq_chain := by certify 3

end SolvedEqChain

end Tamalean.Test.Search.SolvedFormulas
