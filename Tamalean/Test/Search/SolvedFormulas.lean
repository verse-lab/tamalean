import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Search.SolvedCheckHarness

/-!
# Formulas of a solved leaf and the built trace

Two models in the scope of the completeness statements, each with a false lemma (Tamarin 1.10.0
falsifies both) whose search reached a leaf that the solved check accepted, while the trace the
construction built from it did not realize it: a formula of the leaf was false on the trace.
`certify` stayed sound, since the witness check rejected the trace, but found no attack.

* **A universal whose guard's variable a definition fixes** (`SolvedUniversal`): the negation of
  the lemma has `∀#4. ¬Pa(?0) @ #4 ∨ #4 = #2 ∨ #4 = #3`, and a leaf had `?0 = 'c'` and three
  more steps of `P`, chased for the `S` that the two steps of `Q` take, which log `Pa('c')`.  The
  saturation bound the guard's free `?0` to itself, which does not match `Pa('c')`, so the check
  found the universal saturated, and the built trace had the five steps of `P`.  The saturation
  now binds a free variable of a guard to what the context's definitions resolve it to
  (`Search.saturationMove?`), so it takes the universal's instances at those steps.  Every
  solved leaf now realizes its leaf, and `certify` finds the attack that the model's comment
  names: two steps of `P` and one of `Q`, whose one `E('c')` stands for both `E` of the lemma.
* **The construction's public names** (`SolvedNames`): the rules mention every name the
  construction tries for one public variable (`A` to `Z`, `A1`), and `P0`; the construction falls
  back to `P` and the variable's number, `P0`, which the leaf's `?0 ≠ 'P0'` excludes.  This is
  where the gap `ConstructionGaps.formulasLeft` fails (`Tamalean/Core/Search/Completeness.lean`).

A third model fails the same way with a universal (`SolvedUniversalNames`).  Its lemma
`All x #i. Got(x) @ i ==> Ex #j. Got('P0') @ j` is false: one step of `Pub` at the name `'A'`
violates it.  The negation has `∀#1. ¬Got('P0') @ #1` and the observation `Got(?0)`, which the
guard does not match, since `?0` has no definition, so the check finds the universal saturated.
The construction names `?0` `P0`, as in `SolvedNames`, and the built trace falsifies the
universal.  This is where the gap `ConstructionGaps.universalsHold` fails.
-/

namespace Tamalean.Test.Search.SolvedFormulas

tamarin_theory_file "../Spthy/spthy/solved_universal.spthy"
tamarin_theory_file "../Spthy/spthy/solved_names.spthy"
tamarin_theory_file "../Spthy/spthy/solved_universal_names.spthy"

namespace SolvedUniversal

/--
error: 8 open leaves
  1. solved: builds yes, checks yes, non-redundant yes, realizes yes
  2. solved: builds yes, checks yes, non-redundant yes, realizes yes
  3. solved: builds yes, checks yes, non-redundant yes, realizes yes
  4. solved: builds yes, checks yes, non-redundant yes, realizes yes
  5. solved: builds yes, checks yes, non-redundant yes, realizes yes
  6. solved: builds yes, checks yes, non-redundant yes, realizes yes
  7. solved: builds yes, checks yes, non-redundant yes, realizes yes
  8. solved: builds yes, checks yes, non-redundant yes, realizes yes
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
  1. solved: builds yes, checks no, non-redundant yes, realizes no ($?0 ≠ $P0 does not hold: )  ← NOT AS THE CHECK SAYS
every solved leaf builds, checks, is non-redundant and realizes its leaf: no; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.only_p := by solved_table

end SolvedNames

namespace SolvedUniversalNames

/--
error: 1 open leaf
  1. solved: builds yes, checks no, non-redundant yes, realizes no ((∀#1. ¬Got($P0) @ #1) does not hold: )  ← NOT AS THE CHECK SAYS
every solved leaf builds, checks, is non-redundant and realizes its leaf: no; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.some_p0 := by solved_table

end SolvedUniversalNames

end Tamalean.Test.Search.SolvedFormulas
