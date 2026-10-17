import Tamalean.Examples.Minimal.Properties
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Search.SolvedCheckHarness

/-!
# Formulas of a solved leaf that the built trace falsifies

Two models in the scope of the completeness statements, each with a false lemma (Tamarin 1.10.0
falsifies both) whose search reaches a leaf that the solved check accepts, while the trace the
construction builds from it does not realize it: a formula of the leaf is false on the trace.
`certify` stays sound, since the witness check rejects the trace, but finds no attack.  They are
where the gaps `ConstructionGaps.universalsHold` and `ConstructionGaps.formulasLeft` fail
(`Tamalean/Core/Search/Completeness.lean`).

* **A universal whose guard's variable a definition fixes** (`SolvedUniversal`): the negation of
  the lemma has `∀#4. ¬Pa(?0) @ #4 ∨ #4 = #2 ∨ #4 = #3`, and the leaf has `?0 = 'c'` and three
  more steps of `P`, chased for the `S` that the two steps of `Q` take, which log `Pa('c')`.  The
  saturation binds the guard's free `?0` to itself, which does not match `Pa('c')`, so the check
  finds the universal saturated; the built trace has the five steps of `P`.
* **The construction's public names** (`SolvedNames`): the rules mention every name the
  construction tries for one public variable (`A` to `Z`, `A1`), and `P0`; the construction falls
  back to `P` and the variable's number, `P0`, which the leaf's `?0 ≠ 'P0'` excludes.
-/

namespace Tamalean.Test.Search.SolvedFormulas

tamarin_theory_file "../Spthy/spthy/solved_universal.spthy"
tamarin_theory_file "../Spthy/spthy/solved_names.spthy"

namespace SolvedUniversal

/--
error: 1 open leaf
  1. solved: builds yes, checks no, non-redundant yes, realizes no ((∀#4. ((¬Pa($c) @ #4 ∨ #4 = #2) ∨ #4 = #3)) does not hold: #2 at 5, #3 at 6)  ← NOT AS THE CHECK SAYS
every solved leaf builds, checks, is non-redundant and realizes its leaf: no; leaves that do so although the check rejects them: 0
-/
#guard_msgs in
example : Lemmas.third_producer := by solved_table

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

end Tamalean.Test.Search.SolvedFormulas
