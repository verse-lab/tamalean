module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.SourceTables

/-!
# The commitment protocol's table, refined under its restrictions

The commitment protocol of Tamarin's examples (`spthy/commitment_protocol.spthy`, CSF 2017) has
three restrictions and a sources lemma, `invariant_sources`. The reader states every lemma under
the restrictions (`ModuloTheory.HoldsUnder registry.textbook restrictions φ`). The steps are
those of the benchmark harness: the sources lemma proved first, by induction, then the model's
table refined by it (`source_table with`), then the other lemmas, each with the `[reuse]` lemmas
before it (`Lemmas.l.reused`), each with the harness's fuel, 1000.

* **`invariant_sources`** is proved by `certify by_induction` in the search's own order, with
  Tamarin's treatment of the induction hypothesis (`ranked_by .induction`). Under Tamarin's
  smart ranking, the default, the search did not end in 30 minutes: in a step case it works on
  the `KU` goals of the received message before the state premise `St_I`. The model's own
  guidance, Tamarin's `I`, has no port.
* **`source_table with [invariant_sources]`** takes it, a lemma under the restrictions, and
  registers the refined table as the model's sources under them.
* **The `[reuse]` lemmas** `commit_unique`, `token_compromise_source` and `force_nonce_ordering`
  are under the same restrictions, so `certify` reads the refined table for each. With it,
  `force_nonce_ordering`'s plan has 189 nodes and 77 leaves; with the model's unrefined table it
  has 247 nodes and 99 leaves. The other two have the same plan either way.

The later lemmas are left out. `matching_detects_prior_misuse` is proved with the table too, in
about 9 minutes (5,410 nodes; without the table 6,473 nodes, in about 11 minutes): too long for a
test. `detect_sound`, `correct_dolevyao` and `sent_commit_implies_generated` did not end within
the 10 to 30 minutes they were given with the table, and the lemmas that reuse
`sent_commit_implies_generated` were not reached.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Sources.CommitmentUnderRestrictions

tamarin_theory_file "../Spthy/spthy/commitment_protocol.spthy"

namespace commitment_example

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

theorem invariant_sources : Lemmas.invariant_sources := by
  certify by_induction 1000 with Lemmas.invariant_sources.reused ranked_by .induction

source_table with [invariant_sources]

/-- The table is under the model's restrictions. -/
example : registry_refinedTable.restrictions = restrictions := rfl

theorem commit_unique : Lemmas.commit_unique := by
  certify 1000 with Lemmas.commit_unique.reused

theorem token_compromise_source : Lemmas.token_compromise_source := by
  certify 1000 with Lemmas.token_compromise_source.reused

set_option Elab.async false in
set_option tamalean.certifyStats true in
/--
info: certify: plan of 189 nodes, 77 leaves, all by a reflected closer: freshTwiceClash ×33, orderClash ×13, clashEquation ×21, irreducibleHead ×10, 25 eager splits, 1 merges, checked over non-redundant traces, with the sources under the restrictions of the trace
---
info: certify: census: kuImplicit 25, solveAction 23, substitute 18, freshUnique 13, instantiate 10, variants 10, openExistsMsg 4, solvePremise 4, openExistsFormula 2, kuUnique 1, splitNotBefore 1, substituteSlot 1; 6 substitute steps right after a source case or table entry; 55 nodes below a fresh name's source, 22 of them below a freshUnique at its case
-/
#guard_msgs in
theorem force_nonce_ordering : Lemmas.force_nonce_ordering := by
  certify 1000 with Lemmas.force_nonce_ordering.reused

/--
info: 'Tamalean.Test.Sources.CommitmentUnderRestrictions.commitment_example.force_nonce_ordering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms force_nonce_ordering

end commitment_example

end Tamalean.Test.Sources.CommitmentUnderRestrictions
