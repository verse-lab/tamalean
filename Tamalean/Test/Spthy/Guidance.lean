module

public import Tamalean.Core
meta import Tamalean.Core

/-!
# The `.spthy` reader accepts the guidance a model gives Tamarin's search

`spthy/guidance.spthy` gives Tamarin's proof search every kind of guidance a model can give: a
`heuristic:` line, a `tactic:` block whose tests take strings with a lone quote and a `//` (which
are raw there: no public name, no comment), the lemma attributes `heuristic=…` (an oracle with its
path, a tactic, two letters), and the fact marks `[+]` and `[-]` on a rule's premise, action and
conclusion and on a lemma's action atom.  `tamarin-prover` 1.12 reads it.

The reader reads it and checks it with Tamarin's grammar, keeps nothing of it, and says so in one
info message: no ranking here reads it, so a search on the model is not at equal guidance with
Tamarin's.  The lemmas are stated as in a file without guidance.  What Tamarin rejects is an
error: an unknown ranking, a second `heuristic:` line, a `prio:` clause without a test, and the
attribute `heuristic` without `=`.
-/

@[expose] public section

namespace Tamalean.Test.Spthy.Guidance

open Tamalean.Core

/--
info: spthy/guidance.spthy:13:1: tamarin_theory_file: the guidance the model gives Tamarin's proof search (`heuristic:`, 1 `tactic:` block, `heuristic=` on 3 lemmas, 4 marks `[+]`/`[-]`) is read and checked, not used: no ranking here reads it, `tamarinSmart` included, and `certify` ranks by its `ranked_by` clause or by the model's `DefaultHeuristic`, so a search on this model is not at equal guidance with Tamarin's
-/
#guard_msgs in
tamarin_theory_file "spthy/guidance.spthy"

namespace SpthyGuidance

/-- The lemmas are stated as in a file without guidance, the marked atom as the plain one. -/
example : Lemmas.key_used =
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All k #i. Used(k) @ #i ==> Ex #j. Started(k) @ #j & #j < #i) := rfl

/-- The marked facts are read as they are. -/
example : StartRule.conclusions.length = 2 := rfl

end SpthyGuidance

-- An unknown ranking is an error, as in Tamarin.
/--
error: spthy/err_ranking.spthy:9:13: tamarin_theory_file: unknown ranking `x`: expected a ranking of Tamarin's proof search: `s`, `S`, `o`, `O`, `p`, `P`, `c`, `C`, `i`, `I`, or a tactic `{name}`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_ranking.spthy"

-- A second `heuristic:` line is an error, as in Tamarin ("default heuristic already defined").
/--
error: spthy/err_heuristic_twice.spthy:11:1: tamarin_theory_file: a second `heuristic:`: a theory has one
-/
#guard_msgs in
tamarin_theory_file "spthy/err_heuristic_twice.spthy"

-- A `prio:` clause needs a test, as in Tamarin.
/--
error: spthy/err_tactic_test.spthy:12:1: tamarin_theory_file: expected a test after `prio:`: a function and its strings, as `regex "…"`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_tactic_test.spthy"

-- The attribute `heuristic` needs `=` and a ranking, as in Tamarin.
/--
error: spthy/err_lemma_heuristic.spthy:11:16: tamarin_theory_file: expected `=` and a ranking after the attribute `heuristic`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_lemma_heuristic.spthy"

end Tamalean.Test.Spthy.Guidance
