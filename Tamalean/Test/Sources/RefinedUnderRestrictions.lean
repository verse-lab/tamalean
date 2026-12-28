module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.SourceTables

/-!
# Source tables refined by a sources lemma proved under restrictions

The model is NSLPK3 with one more rule, `Inject`, and a restriction, `NoInject`, that rules it out
(`spthy/nslpk3_restricted.spthy`).  `Inject` sends a first message of the protocol on a fresh
nonce without the action `OUT_I_1`, so the sources lemma `types` is false over every trace; under
`NoInject` it holds, as in NSLPK3.  The reader states each lemma of the file under the theory's
restrictions, `types` over the model's non-redundant traces (`restating_non_redundant`):
`ModuloTheory.HoldsNonRedundantUnder registry restrictions φ`.

* **`types`** is proved under the restriction by `certify by_induction`.
* **`source_table with [typesNR]`** takes a theorem under restrictions.  The table it computes is
  certified over the traces the criteria keep on which the restrictions hold
  (`RedundancyCriteria.NonRedundantUnder R restrictions`), not over all the traces the criteria
  keep: `types` holds on those only.  The line registers it as the model's sources under the
  restrictions (`DefaultGraphSourcesUnderRestrictions`, `CertifiedGraphSourcesOn` for those
  traces), not as its sources for its criteria.
* **`certify` reads it** on a lemma whose restrictions contain the table's (the kernel decides
  `TraceFormula.restrictionsIn`): it enters such a goal with the restrictions on its trace
  (`Seed.holdsNonRedundant_restricted_of_seedOf`), and each leaf checks its plan with the
  table's sources from them (`checkLeafPlan_sound_graphOn`).  `certifyStats` says so.  A lemma
  over every trace, or under restrictions that leave out the table's, reads the model's
  unrefined sources, as before.
* **`nonce_secrecy`**, under `NoInject`, is proved with the refined table.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Sources.RefinedUnderRestrictions

tamarin_theory_file "../Spthy/spthy/nslpk3_restricted.spthy" restating_non_redundant [types]

namespace NSLPK3Restricted

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- The goals of the model's table: `~?0`, `aenc(?0, ?1)` and `pk(?0)`. -/
def goals : List protocolSig.GTermPattern := [mv 0, .func Fun.aenc [mv 0, mv 1], .func Fun.pk [mv 0]]

/-! ## `types`, under the restriction -/

theorem typesNR : Lemmas.types := by
  certify by_induction

/-! ## The table refined by `types` -/

source_table raw for registry goals goals

source_table with [typesNR]

-- The refined table has fewer cases than the raw one: `types` drops the partial
-- deconstructions.
#guard (registry_refinedTable.map (·.cases.length)).sum < (raw.map (·.cases.length)).sum

/-- Its restrictions are the theory's. -/
example : registry_refinedTable.restrictions = restrictions := rfl

/-- It is registered as the model's sources under those restrictions. -/
example : DefaultGraphSourcesUnderRestrictions.restrictions (registry := registry) =
    registry_refinedTable.restrictions := rfl

/-- Its sources are the refined table, then the frontend's table of premise goals. -/
example : DefaultGraphSourcesUnderRestrictions.sources (registry := registry) =
    SourceEntry.graphSourcesD false registry_refinedTable registry_refinedTable_cases
        registry_refinedTable_data registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTable
        (List.map SourceEntry.cases registry_premiseTable)
        registry_premiseTable_data registry_premiseTable_data_eq := rfl

/-- Their certificate is over the traces the criteria keep on which the restrictions hold. -/
example : CertifiedGraphSourcesOn registry
    (criteria.NonRedundantUnder registry_refinedTable.restrictions)
    (SourceEntry.graphSourcesD false registry_refinedTable registry_refinedTable_cases
        registry_refinedTable_data registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTable
        (List.map SourceEntry.cases registry_premiseTable)
        registry_premiseTable_data registry_premiseTable_data_eq) := inferInstance

-- It is not registered as the model's sources for its criteria: those are the model's table.
#guard (DefaultGraphSourcesUnderCriteria.sources (registry := registry)).length ==
  (registry_sourceTable.length + registry_premiseTable.length)

/-! ## Which lemmas read it -/

-- A lemma under the theory's restrictions reads it.
/--
info: certify: plan of 4 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces, with the sources under the restrictions of the trace
---
info: certify: census: decomposeFormula 1, openExistsFormula 1, openExistsMsg 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem revealed_under :
    ModuloTheory.HoldsNonRedundantUnder registry restrictions
      (tamarinFormula All A #i. RevLtk(A) @ #i ==> Ex #j. RevLtk(A) @ #j) := by
  set_option tamalean.certifyStats true in
  certify

-- A lemma over every trace does not.
/--
info: certify: plan of 1 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: ; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem revealed_every :
    ModuloTheory.Holds registry
      (tamarinFormula All A #i. RevLtk(A) @ #i ==> Ex #j. RevLtk(A) @ #j) := by
  set_option tamalean.certifyStats true in
  certify

-- Nor does a lemma under restrictions that leave out the table's.
/--
info: certify: plan of 1 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: ; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem revealed_none :
    ModuloTheory.HoldsNonRedundantUnder registry []
      (tamarinFormula All A #i. RevLtk(A) @ #i ==> Ex #j. RevLtk(A) @ #j) := by
  set_option tamalean.certifyStats true in
  certify

/-! ## `nonce_secrecy` -/

-- With the refined table, under the default `maxHeartbeats`; the kernel checks the plan in
-- pieces.
set_option Elab.async false in
set_option tamalean.certifyStats true in
/--
info: certify: the kernel checks the plan of 320 nodes in 2 pieces of [185, 136] nodes
---
info: certify: plan of 320 nodes, 142 leaves, all by a reflected closer: clashEquation ×6, syntactic ×24, freshTwiceClash ×98, openContra ×14, 6 eager splits, 0 merges, checked over non-redundant traces, with the sources under the restrictions of the trace
---
info: certify: census: substitute 259, substituteSlot 206, freshUnique 109, nodeEq 70, solveAction 43, kuUnique 15, edgeUnique 14, kdBeforeKu 9, kuImplicit 9, decomposeFormula 3, openExistsMsg 3, chainUnique 1, openExistsAction 1, openExistsFormula 1, solvePremise 1; 135 substitute steps right after a source case or table entry; 872 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
theorem nonce_secrecy : Lemmas.nonce_secrecy := by
  certify

/--
info: 'Tamalean.Test.Sources.RefinedUnderRestrictions.NSLPK3Restricted.nonce_secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy

/-! ## Where the command refuses a theorem under restrictions -/

-- A table over every trace takes no theorem under restrictions: it holds on the traces they
-- admit only.
/--
error: source_table: `nonce_secrecy` holds on the traces its restrictions admit, and this table is over every trace: a table refined under restrictions is certified over the traces the criteria keep on which they hold, and read by `certify`
-/
#guard_msgs in
run_cmd do
  Tamalean.Engine.Refutation.Interactive.sourceTableCore (some `everyTrace) (some (← `(registry)))
    true (goals? := some (← `(goals))) (theorems := #[Lean.mkIdent `nonce_secrecy])

end NSLPK3Restricted

end Tamalean.Test.Sources.RefinedUnderRestrictions
