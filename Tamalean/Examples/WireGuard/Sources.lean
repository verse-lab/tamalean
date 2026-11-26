module

public import Tamalean.Examples.WireGuard.Heuristic
meta import Tamalean.Examples.WireGuard.Heuristic

/-!
# `lemma sources [sources]`, by `certify`, and the model's table refined by it

`sources` is WireGuard's sources lemma: a message of one of the three formats that a step
receives was sent as such by an honest step, or the attacker knew each of its fields before; and
a session identifier a loop step takes as known was sent by the session that made it, or known to
the attacker before.  It is about `KU`, so it is restated over the model's non-redundant traces,
Tamarin's reading of it (`sourcesNR`), and proved there as Tamarin proves it: by induction
(`certify by_induction`, Tamarin's `inductionHint` for a sources lemma), with the model's raw
tables, which the frontend registers.  The search runs with WireGuard's ranking
(`Heuristic.lean`), as Tamarin runs with the model's oracle, at the fuel 36 the step case of
`InFormat4` needs.

The lemma then refines the model's table (`source_table with [sourcesNR]`, which makes
`WireGuard.registry_refinedTable`), as Tamarin refines its precomputed sources by a sources
lemma: the line registers it, followed by the table of the model's premise goals, as the graph
sources the tactics read for the traces the criteria keep.
-/

@[expose] public section

namespace Tamalean.Examples.WireGuard

open Tamalean.Core

/-- The formula of `lemma sources [sources]`, conjunct by conjunct, grouped as the file's reader
groups it (`&` to the left). -/
abbrev sourcesFormula : TraceFormula protocolSig :=
  .and (.and (.and (.and
    (tamarinFormula All x1 x2 x3 x4 x5 x6 x7 #i.
      InFormat1(format1(x1, x2, x3, x4, x5, x6, x7)) @ #i ==>
        (Ex #j. OutFormat1(format1(x1, x2, x3, x4, x5, x6, x7)) @ #j) |
        (((((((Ex #k. KU(x1) @ #k & #k < #i)
          & (Ex #k. KU(x2) @ #k & #k < #i))
          & (Ex #k. KU(x3) @ #k & #k < #i))
          & (Ex #k. KU(x4) @ #k & #k < #i))
          & (Ex #k. KU(x5) @ #k & #k < #i))
          & (Ex #k. KU(x6) @ #k & #k < #i))
          & (Ex #k. KU(x7) @ #k & #k < #i)))
    (tamarinFormula All x1 x2 x3 x4 x5 x6 x7 #i.
      InFormat2(format2(x1, x2, x3, x4, x5, x6, x7)) @ #i ==>
        (Ex #j. OutFormat2(format2(x1, x2, x3, x4, x5, x6, x7)) @ #j) |
        (((((((Ex #k. KU(x1) @ #k & #k < #i)
          & (Ex #k. KU(x2) @ #k & #k < #i))
          & (Ex #k. KU(x3) @ #k & #k < #i))
          & (Ex #k. KU(x4) @ #k & #k < #i))
          & (Ex #k. KU(x5) @ #k & #k < #i))
          & (Ex #k. KU(x6) @ #k & #k < #i))
          & (Ex #k. KU(x7) @ #k & #k < #i))))
    (tamarinFormula All x1 x2 x3 x4 #i.
      InFormat4(format4(x1, x2, x3, x4)) @ #i ==>
        (Ex #j. OutFormat4(format4(x1, x2, x3, x4)) @ #j) |
        ((((Ex #k. KU(x1) @ #k & #k < #i)
          & (Ex #k. KU(x2) @ #k & #k < #i))
          & (Ex #k. KU(x3) @ #k & #k < #i))
          & (Ex #k. KU(x4) @ #k & #k < #i))))
    (tamarinFormula All sidR #i. AlreadyKnownSIDR(sidR) @ #i ==>
      (Ex #j. SendSIDR(sidR) @ #j) | (Ex #k. KU(sidR) @ #k & #k < #i)))
    (tamarinFormula All sidI #i. AlreadyKnownSIDI(sidI) @ #i ==>
      (Ex #j. SendSIDI(sidI) @ #j) | (Ex #k. KU(sidI) @ #k & #k < #i))

/-- The file's statement of `sources` (`Lemmas.sources`) is this formula, over every trace of
the full attacker. -/
example : Lemmas.sources =
    ModuloTheory.Holds registry.withDestructorConstructions sourcesFormula := rfl

-- SCRATCH (wg-security study, never committed upstream): compiled check of the plan, and statistics.
set_option tamalean.nativeCheck true
set_option tamalean.certifyStats true

/-- **`lemma sources [sources]` of `wireguard.spthy`**, over the model's non-redundant traces,
modulo all of its equations.  Proved by Tamarin's induction (`certify by_induction`): one step
case per conjunct, each with the hypotheses of all five, with the model's raw source table and the
table of its premise goals, ranked by WireGuard's ranking at the fuel 36. -/
theorem sourcesNR : ModuloTheory.HoldsNonRedundant registry sourcesFormula := by
  certify by_induction 36 ranked_by ranking

/-! **The model's table refined by its sources lemma**, Tamarin's refined sources: every goal's
entry computed with the model's criteria and refined by `sources` (`sourcesNR`), each entry's
certificate citing that theorem.  The line names the table `WireGuard.registry_refinedTable` and
registers it, followed by the table of the model's premise goals
(`WireGuard.registry_premiseTable`), as the graph sources the tactics read for the traces the
criteria keep, in place of the frontend's raw table. -/

source_table with [sourcesNR]

end Tamalean.Examples.WireGuard
