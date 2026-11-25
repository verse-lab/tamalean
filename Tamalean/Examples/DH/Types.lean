module

public import Tamalean.Examples.DH.Properties
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Examples.DH.Properties
meta import Tamalean.Engine.Tactics.SourceTables
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# `lemma types [sources]`, by `certify`, and the model's table refined by it

    lemma types [sources]:
      "All y m #i. IN_ALICE(y, m) @ #i ==>
         (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)"

`types` is the sources lemma of `dh.spthy`: a helper lemma that prunes the search of the other
lemmas.  It is stated over the non-redundant traces of `Model.lean`'s registry, with every
equation of `dh.spthy` (`Properties.types`), and proved by Tamarin's induction
(`certify by_induction`) with the model's raw table and the table of its premise goals, which the
frontend registers (`DH.registry_sourceTable`, `DH.registry_premiseTable`).  Tamarin proves it the
same way: a sources lemma is proved with the raw sources (`lemmaSourceKind`, Tamarin's
`lib/theory/src/Lemma.hs:38-41`) and by induction (`inductionHint`,
`lib/theory/src/ClosedTheory.hs:119-121`), over its normal dependency graphs, which the model's
non-redundant traces stand for (`LIMITATIONS.md` §8).

The lemma then refines the model's whole table (`source_table with [types_proved]`, which makes
`DH.registry_refinedTable`), as Tamarin refines its precomputed sources by its sources lemmas.
The raw table's entry of `KU(sign(?0, ?1))` has, besides the construction and the receipt of
Alice's or Bob's signed output, a partial deconstruction: Alice's echoed `Y` read out of her
signed output, which a use follows into another of Alice's signatures without end.  `types`
closes it: its instance at Alice's step says that `KU(Y)` came before her step, while the chain's
`KD(Y)` comes after it (a cycle), or that Bob logged `OUT_BOB` of the message.  The refined entry
has Tamarin's three cases (`Test/Sources/RefinedEntry.lean`).  The line registers the refined
table, followed by the table of the premise goals, as the model's graph sources for the traces
its criteria keep.
-/

public section

namespace Tamalean.Examples.DH.Types

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.DH Tamalean.Examples.DH.DH

/-- **`lemma types [sources]` of `dh.spthy`**, over the model's non-redundant traces, modulo all
of its equations: exactly `Properties.types`.  Proved by Tamarin's induction (`certify
by_induction`) with the model's raw table and premise table, which the frontend registers: a plan
of 75 nodes, the plan the same tactic finds over the model without the verify equation
(`PossibilityLaw.types_nonRedundant`). -/
theorem types_proved : Properties.types := by
  certify by_induction

/-! **The model's table refined by its sources lemma**, Tamarin's refined sources: every goal's
entry computed with the model's criteria and refined by `types` (`types_proved`), each entry's
certificate citing its theorem.  The line names the table `DH.registry_refinedTable` and registers
it as the graph sources the tactics read for the traces the criteria keep, followed by the table of
the model's premise goals, which the frontend computes (`DH.registry_premiseTable`), Tamarin's
sources of protocol facts; they take the place of the frontend's raw table. -/

source_table with [types_proved]

end Tamalean.Examples.DH.Types
