module

public import Tamalean.Core
meta import Tamalean.Core

/-!
# The `.spthy` reader keeps the guidance a model gives Tamarin's search

`spthy/guidance.spthy` gives Tamarin's proof search every kind of guidance a model can give: a
`heuristic:` line, a `tactic:` block whose tests take strings with a lone quote and a `//` (which
are raw there: no public name, no comment), the lemma attributes `heuristic=…` (an oracle with its
path, a tactic, two letters), and the fact marks `[+]` and `[-]` on a rule's premise, action and
conclusion and on a lemma's action atom.  `tamarin-prover` 1.12 reads it.

The reader reads it as Tamarin does, keeps it as data in `SpthyGuidance.guidance`
(`Spthy.Guidance`), and says so: an info message for `heuristic:`, `tactic:` and `heuristic=`,
and the warning about the marks.  No ranking reads the data; `Guidance.rankingOf` gives the
rankings Tamarin uses for a lemma.  The lemmas are stated as in a file without guidance.
-/

@[expose] public section

namespace Tamalean.Test.Spthy.Guidance

open Tamalean.Core Tamalean.Core.Frontend.Spthy

/--
warning: spthy/guidance.spthy:24:29: tamarin_theory_file: the fact annotations `[+]` and `[-]` (4 in the file) are kept as data (`SpthyGuidance.guidance`), and no ranking here reads them, `tamarinSmart` included: they order Tamarin's proof search, so a search on this model is not at equal guidance with Tamarin's
---
info: spthy/guidance.spthy:13:1: tamarin_theory_file: the guidance the model gives Tamarin's proof search (`heuristic:`, 1 `tactic:` block, `heuristic=` on 3 lemmas) is kept as data (`SpthyGuidance.guidance`), and no ranking here reads it: `certify` ranks by its `ranked_by` clause or by the model's `DefaultHeuristic` (Tamarin's smart ranking), so a search on this model is not at equal guidance with Tamarin's
-/
#guard_msgs in
tamarin_theory_file "spthy/guidance.spthy"

namespace SpthyGuidance

/-- The theory's `heuristic:` line. -/
example : guidance.heuristic = [.builtin 'C'] := rfl

/-- Each lemma's `heuristic=`: an oracle with its path, a tactic, and two letters, each a ranking
(Tamarin prints `heuristic=s C`). -/
example : guidance.lemmas =
    [("key_secret", [.oracle false (some "oracle.py")]),
     ("key_used", [.tactic "keysFirst"]),
     ("exists_use", [.builtin 's', .builtin 'C'])] := rfl

/-- The `tactic:` block, its tests as written: the strings keep their lone quote and their `//`. -/
example : guidance.tactics =
    [{ name := "keysFirst", presort := some "s",
       prio := [{ ranking := some "smallest",
                  tests := ["regex \"!KU\\( *~k\" | isFactName \"Key\"",
                            "regex \"\\('\" & not isFactName \"Out\""] }],
       deprio := [{ tests := ["regex \"senc\\(.*//\""] }] }] := rfl

/-- The marks, in the order of the file: a rule's action, conclusion and premise, and a lemma's
action atom, each with its position there. -/
example : guidance.marks =
    [{ place := .action, owner := "Start", index := 0, fact := "Started", first := true },
     { place := .conclusion, owner := "Start", index := 0, fact := "Key", first := true },
     { place := .premise, owner := "Use", index := 1, fact := "Key", first := false },
     { place := .lemma, owner := "key_used", index := 0, fact := "Used", first := true }] := rfl

/-- The rankings Tamarin uses for a lemma: its own `heuristic=`, else the theory's line. -/
example : guidance.rankingOf "key_used" = [.tactic "keysFirst"] := rfl
example : guidance.rankingOf "some_other_lemma" = [.builtin 'C'] := rfl

/-- The premises a port of Tamarin's smart ranking solves last: `Use`'s `Key(k)[-]`. -/
example : guidance.markedPremises (first := false) = [("Use", 1)] := rfl

/-- The lemmas are stated as in a file without guidance, the marked atom as the plain one. -/
example : Lemmas.key_used =
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All k #i. Used(k) @ #i ==> Ex #j. Started(k) @ #j & #j < #i) := rfl

end SpthyGuidance

-- An unknown ranking is an error, as in Tamarin.
/--
error: spthy/err_ranking.spthy:9:13: tamarin_theory_file: unknown ranking `x`: expected a ranking of Tamarin's proof search: `s`, `S`, `o`, `O`, `p`, `P`, `c`, `C`, `i`, `I`, or a tactic `{name}`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_ranking.spthy"

end Tamalean.Test.Spthy.Guidance
