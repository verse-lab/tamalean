module

public import Tamalean.Test.Sources.SeededEntry
meta import Tamalean.Test.Sources.SeededEntry

/-!
# A source table over every trace, refined by a lemma that holds on every trace

`source_table_all_traces` computes a model's table with the data of no criteria, certified over
every trace.  With `with [thm, …]` its entries are refined by theorems that hold on every trace, as
`source_table with` refines a table under the criteria: each entry starts from its goal with the
lemmas seeded in front, the unfolding takes their instances, and the certificate cites each
theorem (`ReusableLemma.seeded_holds`).  A theorem that holds only on the traces some criteria keep
is refused: the entries are certified over every trace.  `source_table_all_traces with [thm, …]`
refines the model's whole table so and registers it as the model's sources over every trace
(`DefaultGraphSources`, `CertifiedGraphSources`), which `certify_all_traces` and the steps over
every trace read.

The model is `Test/Sources/SeededEntry.lean`'s: a sender who outputs `senc(~m, k)`, and a step
`Open` that outputs `senc('x', k)` and logs `Opened(k)`, behind a `Gate(k)` that no trace has.
`never_opened`, that no step logs `Opened`, holds on every trace (`certify_all_traces`).  Seeded,
its instance drops `Open`'s branch from the entry of `KU(senc(?0, ?1))`.  The two entries compared
are computed with the premise depth 4: with the default, `0`, the unfolding solves `Open`'s
premise `Gate(k)` by its two producers, whose `Never(k)` no rule produces, and drops the branch
without the lemma.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Test.Sources.SeededEntry Tamalean.Test.Sources.SeededEntry.SeededGate
open Tamalean.Spec

namespace Tamalean.Test.Sources.RefinedAllTraces

/-! ## The entry of one goal, with the lemma and without -/

set_option tamalean.sourceTableDepth 4 in
source_table_all_traces sencSeeded for registry goals [sencP (mv 0) (mv 1)] with [never_opened]
set_option tamalean.sourceTableDepth 4 in
source_table_all_traces sencBare for registry goals [sencP (mv 0) (mv 1)]

-- with the seed, the entry records it, and `Open`'s branch is dropped
#guard sencSeeded.map (·.seeds.length) == [1]
#guard sencBare.map (·.seeds.length) == [0]
#guard (sencSeeded.map (·.cases.length)).sum < (sencBare.map (·.cases.length)).sum

/-- The entries' certificates are over every trace. -/
example : ∀ e ∈ sencSeeded, e.CheckedOn registry
    (RedundancyCriteria.none (registry := registry)).checkerData fun _ => True :=
  sencSeeded.checked

-- A theorem that holds only on the traces the criteria keep does not refine a table over every
-- trace.
/--
error: source_table: `never_opened_nonRedundant` holds on the traces the criteria keep, and this
table is over every trace
-/
#guard_msgs in
source_table_all_traces sencBad for registry goals [sencP (mv 0) (mv 1)]
  with [never_opened_nonRedundant]

/-! ## The model's whole table, registered as its sources over every trace -/

source_table_all_traces with [never_opened]

/-- The sources over every trace are the refined table, then the frontend's table of premise goals
over every trace, with their certificate there. -/
example : DefaultGraphSources.sources (registry := registry) =
    SourceEntry.graphSourcesD false registry_refinedTableAll registry_refinedTableAll_cases
        registry_refinedTableAll_data registry_refinedTableAll_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTableAll
        (List.map SourceEntry.cases registry_premiseTableAll)
        registry_premiseTableAll_data registry_premiseTableAll_data_eq := rfl

example : CertifiedGraphSources registry
    (SourceEntry.graphSourcesD false registry_refinedTableAll registry_refinedTableAll_cases
        registry_refinedTableAll_data registry_refinedTableAll_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTableAll
        (List.map SourceEntry.cases registry_premiseTableAll)
        registry_premiseTableAll_data registry_premiseTableAll_data_eq) := inferInstance

/-- `certify_all_traces` reads them: the attacker who knows `senc(m, k)` knows `m` and `k`, or
`m` was sent. -/
theorem senc_known :
    ModuloTheory.Holds registry (tamarinFormula
      All m k #i. KU(senc(m, k)) @ #i
        ==> (Ex #j. Sent(m) @ #j) | ((Ex #j. KU(m) @ #j) & (Ex #j. KU(k) @ #j))) := by
  certify_all_traces

/-- And so do the steps over every trace. -/
theorem senc_known_by_hand :
    ModuloTheory.Holds registry (tamarinFormula
      All m k #i. KU(senc(m, k)) @ #i
        ==> (Ex #j. Sent(m) @ #j) | ((Ex #j. KU(m) @ #j) & (Ex #j. KU(k) @ #j))) := by
  refute_enter
  certify_leaf

/--
info: 'Tamalean.Test.Sources.RefinedAllTraces.senc_known' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms senc_known

/--
info: 'Tamalean.Test.Sources.RefinedAllTraces.senc_known_by_hand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms senc_known_by_hand

end Tamalean.Test.Sources.RefinedAllTraces
