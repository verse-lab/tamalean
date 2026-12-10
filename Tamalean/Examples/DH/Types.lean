module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model

/-!
# `lemma types [sources]`, by `certify`, and the model's table refined by it

    lemma types [sources]:
      "All y m #i. IN_ALICE(y, m) @ i ==>
         (Ex #j. KU(y) @ j & j < i) | (Ex #j. OUT_BOB(m) @ j)"

`types` is the sources lemma of `dh.spthy`: a helper lemma that prunes the search of the other
lemmas.  It is about `KU`, so it is restated over the model's non-redundant traces, Tamarin's
reading of a lemma about `KU`, which it proves over its normal dependency graphs (`LIMITATIONS.md`
§8).  Over every trace a lemma about `KU` may say more; the reader states it so
(`Dh.Lemmas.types`, against the full attacker, whose bridge does not take `KU`).  Stated over `K`
instead it would be another lemma, and false: Alice receives the share `y` inside a signed
message, so the attacker who forges that message sends it, and never `y` alone
(`types_over_K_false`, `Tamalean/Test/Textbook/DestructorConstructions/Frontend.lean`).

It is proved as Tamarin proves it: by induction (`certify by_induction`, Tamarin's
`inductionHint`, `lib/theory/src/ClosedTheory.hs:119-121`), with the model's raw table and the
table of its premise goals, which the frontend registers (`Dh.registry_sourceTable`,
`Dh.registry_premiseTable`), as Tamarin proves a sources lemma with its raw sources
(`lemmaSourceKind`, `lib/theory/src/Lemma.hs:38-41`).

The lemma then refines the model's whole table (`source_table with [types]`, which makes
`Dh.registry_refinedTable`), as Tamarin refines its precomputed sources by its sources lemmas.
The raw table's entry of `KU(sign(?0, ?1))` has, besides the construction and the receipt of
Alice's or Bob's signed output, a partial deconstruction: Alice's echoed `Y` read out of her
signed output, which a use follows into another of Alice's signatures without end.  `types`
closes it: its instance at Alice's step says that `KU(Y)` came before her step, while the chain's
`KD(Y)` comes after it (a cycle), or that Bob logged `OUT_BOB` of the message.  The refined entry
has Tamarin's three cases (`Test/Sources/RefinedEntry.lean`).  The line registers the refined
table, followed by the table of the premise goals, as the model's graph sources for the traces
its criteria keep.
-/

@[expose] public section

namespace Tamalean.Examples.DH.Types

open Tamalean.Core Tamalean.Examples.DH.Dh

/-- The formula of `lemma types [sources]`. -/
abbrev typesFormula : TraceFormula protocolSig :=
  tamarinFormula All y m #i. IN_ALICE(y, m) @ #i
    ==> (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)

/-- The reader's statement of `types` is this formula, over every trace of the full attacker. -/
example : Lemmas.types =
    ModuloTheory.Holds registry.withDestructorConstructions typesFormula := rfl

/-- **`lemma types [sources]` of `dh.spthy`**, over the model's non-redundant traces, modulo all
of its equations.  Proved by Tamarin's induction (`certify by_induction`) with the model's raw
table and premise table, which the frontend registers. -/
theorem types : ModuloTheory.HoldsNonRedundant registry typesFormula := by
  certify by_induction

/-! **The model's table refined by its sources lemma**, Tamarin's refined sources: every goal's
entry computed with the model's criteria and refined by `types`, each entry's certificate citing
that theorem.  The line names the table `Dh.registry_refinedTable` and registers it as the graph
sources the tactics read for the traces the criteria keep, followed by the table of the model's
premise goals, which the frontend computes (`Dh.registry_premiseTable`), Tamarin's sources of
protocol facts; they take the place of the frontend's raw table. -/

source_table with [types]

end Tamalean.Examples.DH.Types
