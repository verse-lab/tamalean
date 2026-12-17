module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# The `.spthy` reader skips the guidance a model gives Tamarin's search

`spthy/guidance.spthy` gives Tamarin's proof search every kind of guidance a model can give: a
`heuristic:` line, a `tactic:` block whose tests take strings with a lone quote and a `//` (which
are raw there: no public name, no comment), the lemma attributes `heuristic=…` (an oracle with its
path, a tactic, two letters), and the fact marks `[+]` and `[-]` on a rule's premise, action and
conclusion and on a lemma's action atom.  `tamarin-prover` 1.12 reads it.

The reader skips the guidance, as it skips a comment, and says so in one info message, at the
first piece of it: the search does not follow Tamarin's search guidance.  The lemmas are stated
as in a file without guidance.
-/

@[expose] public section

namespace Tamalean.Test.Spthy.Guidance

open Tamalean.Metatheory Tamalean.Engine

/--
info: spthy/guidance.spthy:13:1: tamarin_theory_file: the search does not follow Tamarin's search guidance, which the reader skips (`heuristic:`, `tactic:`, `heuristic=…` and the marks `[+]`, `[-]`): `certify` ranks by its `ranked_by` clause or by the model's `DefaultHeuristic`, so a search on this model is not at equal guidance with Tamarin's
-/
#guard_msgs in
tamarin_theory_file "spthy/guidance.spthy"

namespace SpthyGuidance

/-- The lemmas are stated as in a file without guidance, the marked atom as the plain one: the
model's statements. -/
example : Lemmas.key_used =
    model.Holds
      (tamarinFormula All k #i. Used(k) @ #i ==> Ex #j. Started(k) @ #j & #j < #i) := rfl

/-- The marked facts are read as they are. -/
example : StartRule.conclusions.length = 2 := rfl

end SpthyGuidance

end Tamalean.Test.Spthy.Guidance
