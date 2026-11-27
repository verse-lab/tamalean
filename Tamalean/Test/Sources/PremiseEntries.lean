module

public import Tamalean.Test.Sources.RefinedEntryNonRedundant
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Test.Sources.RefinedEntryNonRedundant
meta import Tamalean.Engine.Tactics.SourceTables

/-!
# Entries for protocol-fact premises

Tamarin precomputes a source for every protocol fact as well as for `KU` goals (`protoGoals`,
`Theory/Constraint/Solver/Sources.hs`): the goal `F(t.1, …) ▶₀ #i`, a premise of some step, solved
once, and each case saturated, the premises of its producer solved too where they are no loop
breakers.  So the source of a session's state brings the session's earlier steps with their
set-up premises in one step.

Here such an entry is an entry of a **premise goal** (`Search.unfoldPremiseEntry`): a premise of a
rule, whose goal is the rule's node with a metavariable for each parameter, and whose plan solves
that premise first and then follows the producers' premises as a `KU` entry does.  It is a
`SourceEntry` like every other, emitted by `source_table T for registry premises`, with the same
certificate (`SourceEntry.CheckedOn`), and it reaches the checker as a premise source
(`SourceEntry.graphSourcesWithPremises`, certified by `SourceEntry.graphSourcesWithPremisesExtendOn`).
An entry is for one rule's premise, where Tamarin's source is for a fact: a use matches the goal's
node against the node at the premise.

NSLPK3 (`spthy/nslpk3.spthy`):

* **The entries** have Tamarin's protocol-fact sources, case for case: one case for `!Ltk`,
  `!Pk`, `St_I_1` and `St_R_1` at every rule that reads them, and four for `Secret` (`I_2`
  twice, `R_2` twice), each with the producer's premises solved, as in Tamarin's
  (`precomputed-sources/tamarin/nslpk3.refined.txt`).
* **The scope.**  No premise entry passes the test of an entry of a `KU` goal
  (`SourceEntry.scopeB`): its goal is a node.  The completeness statements admit premise sources
  of their own kind (`GraphSource.PremiseKeepsInvariant`): every entry here passes the test of a
  premise entry (`SourceEntry.premiseScopeB`), so the table is one of the scope
  (`PremiseTableScope`), and the model with its source table and these entries as graph sources is
  in the model's part of the scope (`ModelScope`, by `GraphScope.ofTables`).  The frontend
  registers no table of premise goals for a model whose carrier is in the scope, as NSLPK3's is;
  this file registers one by hand.
* **`nonce_secrecy`** with the refined table of `RefinedEntryNonRedundant` and the premise
  entries: the plan solves one premise where it solved eleven (396 → 392 nodes, 150 leaves
  either way); the premise entry of `Secret` brings the role's steps and set-up with it.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search

namespace Tamalean.Test.Sources.PremiseEntries

open Tamalean.Test.Tactics.TraceInduction.NSLPK3
open Tamalean.Test.Sources.RefinedEntryNonRedundant (criteria D)

abbrev S := protocolSig

/-- Print an emitted table: per entry its goal and one line per case in the comparison form
(`Search.caseView`), with the name Tamarin gives the case (`CaseView.tamarinName`). -/
private meta def printTable {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (table : List (SourceEntry Sig)) : IO Unit := do
  for e in table do
    IO.println s!"{entryText registry e}: {plural e.cases.length "case" "cases"}"
    for c in e.cases do
      let v := caseView registry c
      IO.println s!"  [{v.tamarinName}] {v.render}"

/-- The names Tamarin gives an entry's cases, sorted. -/
def tamarinNames (e : SourceEntry S) : List String :=
  (e.cases.map fun c => (caseView registry c).tamarinName).mergeSort (· ≤ ·)

/-! ## The entries -/

source_table premises for registry premises

/--
info: Ltk(?0, ?1) ▶₀ Reveal_ltk: 1 case
  [Register_pk] Ltk($?0, ~?1) by Register_pk | open KU: —
Pk(?1, ?2) ▶₁ I_1: 1 case
  [Register_pk] Pk($?1, pk(~?4)) by Register_pk | open KU: —
Ltk(?0, ?1) ▶₀ R_1: 1 case
  [Register_pk] Ltk($?0, ~?1) by Register_pk | open KU: —
Pk(?3, ?4) ▶₂ R_1: 1 case
  [Register_pk] Pk($?3, pk(~?6)) by Register_pk | open KU: —
St_I_1(?0, ?1, ?2) ▶₀ I_2: 1 case
  [I_1] St_I_1($?0, $?1, ~?2) by I_1 | premises from Register_pk | open KU: —
Ltk(?0, ?3) ▶₁ I_2: 1 case
  [Register_pk] Ltk($?0, ~?3) by Register_pk | open KU: —
Pk(?1, ?5) ▶₃ I_2: 1 case
  [Register_pk] Pk($?1, pk(~?6)) by Register_pk | open KU: —
St_R_1(?0, ?1, ?2, ?3) ▶₀ R_2: 1 case
  [R_1] St_R_1($?0, $?1, ?2, ~?3) by R_1 | premises from Register_pk, Register_pk | open KU: aenc(pair($1, pair(?2, $?1)), pk(~?6))
Ltk(?0, ?4) ▶₁ R_2: 1 case
  [Register_pk] Ltk($?0, ~?4) by Register_pk | open KU: —
Secret(?0, ?1, ?2) ▶₀ Secrecy_claim: 4 cases
  [I_2] Secret($?0, $?1, ?2) by I_2 | premises from I_1, Register_pk, Register_pk, Register_pk | open KU: aenc(pair($2, pair(~?5, pair(?2, $?1))), pk(~?6))
  [I_2] Secret($?0, $?1, ~?2) by I_2 | premises from I_1, Register_pk, Register_pk, Register_pk | open KU: aenc(pair($2, pair(~?2, pair(?7, $?1))), pk(~?6))
  [R_2] Secret($?0, $?1, ~?2) by R_2 | premises from R_1, Register_pk, Register_pk, Register_pk | open KU: aenc(pair($3, ~?2), pk(~?7)), aenc(pair($1, pair(?5, $?1)), pk(~?9))
  [R_2] Secret($?0, $?1, ?2) by R_2 | premises from R_1, Register_pk, Register_pk, Register_pk | open KU: aenc(pair($3, ~?6), pk(~?7)), aenc(pair($1, pair(?2, $?1)), pk(~?9))
-/
#guard_msgs in
#eval printTable registry premises

-- **Tamarin's protocol-fact sources**, case for case: the names of their cases, entry by entry.
#guard premises.map tamarinNames ==
  [["Register_pk"], ["Register_pk"], ["Register_pk"], ["Register_pk"], ["I_1"],
   ["Register_pk"], ["Register_pk"], ["R_1"], ["Register_pk"], ["I_2", "I_2", "R_2", "R_2"]]

-- Each entry solves the premise its goal names, read off its plan: a premise source at that
-- position.  An entry of a `KU` goal is no premise entry.
#guard premises.map (·.premise?) ==
  [some 0, some 1, some 0, some 2, some 0, some 1, some 3, some 0, some 1, some 0]
#guard (SourceEntry.graphSourcesWithPremises premises).map (·.premise) ==
  premises.map (·.premise?)
#guard registry_sourceTable.all (·.premise?.isNone)

/-- The model's own table has no premise entry, so its graph sources of their goals' kinds are
its graph sources. -/
example : SourceEntry.graphSourcesWithPremises registry_sourceTable =
    SourceEntry.graphSources registry_sourceTable :=
  SourceEntry.graphSourcesWithPremises_eq (by decide)

-- None passes the test of an entry of a `KU` goal: its goal is a node.
#guard premises.all fun e => !e.scopeB registry.theory

/-! ## The scope of the completeness statements -/

/-- **Every premise entry is in the scope, as a premise source** (`SourceEntry.premiseScopeB`, the
kernel's verdict): its goal is the node of a protocol rule, and the plan checker returns its
leaves with the goal's side conditions and actions behind them from the goal with them behind it,
so each case keeps the invariant in front of a using context
(`PremiseTableScope.premiseKeepsInvariant`). -/
theorem premisesScope : PremiseTableScope registry D premises :=
  ⟨by decide +kernel, rfl, by decide +kernel⟩

/-- The data `certify` runs with on the model (`builtinData`), with the model's table and the
premise entries as graph sources, as the frontend registers the tables of a model whose carrier
fails the source table's carrier test. -/
abbrev Dprem := builtinData registry [registryPairingHead] registry_mergeFacts
  registryDeductionOrder (.ofConstruction registryFreshConstruction) registry_sourceTable premises

private theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  RegistryEvidence.eq_ofChecks _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)

/-- **NSLPK3 with its table of premise goals is in the model's part of the scope** (`ModelScope`):
its graph sources are the entries of its source table and the premise entries, each a premise
source the scope admits (`GraphScope.ofTables`). -/
theorem premiseModelScope : ModelScope registry Dprem where
  rules := by decide +kernel
  attacker := by decide +kernel
  inFromSend := by decide +kernel
  frFromFresh := by decide +kernel
  nameRules := by decide +kernel
  kuLogged := by decide +kernel
  kuConcluded := by decide +kernel
  frOnlyFromFr := by decide +kernel
  sides := by decide +kernel
  graphSources := ⟨registry_sourceTable,
    TableScope.of_scopeB evidence_eq rfl (fun e he => (registry_sourceTable.checked e he).checks)
      (by decide +kernel) (by decide +kernel) (by decide +kernel),
    .ofTables rfl premisesScope
      (TableLaws.of_nil (by decide +kernel)).invariantOnReached rulesPass
      (by decide +kernel) (by decide +kernel)⟩
  tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
  names := by decide +kernel
  actionsAlone := by decide +kernel

/-- So every graph source of the data is one the scope admits, the premise entries among them. -/
example : ∀ g ∈ Dprem.graphSources, g.InScope registry :=
  premiseModelScope.inScope
    (TableLaws.of_nil (by decide +kernel)).invariantOnReached

/--
info: 'Tamalean.Test.Sources.PremiseEntries.premiseModelScope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms premiseModelScope

/-! ## The certificate -/

/-- **An entry's certificate** over the traces the criteria keep: the kernel's plan check from the
goal, as for an entry of a `KU` goal. -/
example : premises.entry9.CheckedOn registry D criteria.NonRedundant := premises.entry9_checked

/-- **The entries as premise sources**, certified over the traces the criteria keep. -/
example : ∀ g ∈ SourceEntry.graphSourcesWithPremises premises,
    g.ExtendsOn registry criteria.NonRedundant :=
  SourceEntry.graphSourcesWithPremisesExtendOn registry criteria premises.checked

/--
info: 'Tamalean.Test.Sources.PremiseEntries.premises.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms premises.checked

/-! ## Over every trace, and where the command refuses -/

source_table_all_traces premisesAll for registry premises

#guard premisesAll.map tamarinNames == premises.map tamarinNames

/--
error: source_table: a table is of the goals asked for (`goals`) or of the premise goals (`premises`), not both
-/
#guard_msgs in
source_table both for registry goals [] premises

/-! ## `nonce_secrecy` with the premise entries -/

/-- **The refined entries and the premise entries as the model's graph sources** over the traces
the criteria keep, in front of the refined table that `RefinedEntryNonRedundant` registers
(`source_table with [typesNR]`: `registry_refinedTable`). -/
instance (priority := high) : DefaultGraphSourcesUnderCriteria registry :=
  ⟨SourceEntry.graphSources registry_refinedTable ++ SourceEntry.graphSourcesWithPremises premises⟩

instance (priority := high) : CertifiedGraphSourcesOn registry criteria.NonRedundant
    (SourceEntry.graphSources registry_refinedTable ++
      SourceEntry.graphSourcesWithPremises premises) :=
  ⟨GraphSource.extendsOn_append
    (SourceEntry.graphSourcesExtendOn registry criteria registry_refinedTable.checked)
    (SourceEntry.graphSourcesWithPremisesExtendOn registry criteria premises.checked)⟩

set_option Elab.async false in
set_option tamalean.certifyStats true in
/--
info: certify: the kernel checks the plan of 392 nodes in 2 pieces: 193 nodes in the goal's declaration, [200] in auxiliary theorems
---
info: certify: plan of 392 nodes, 150 leaves, all by a reflected closer: clashEquation ×8, freshTwiceClash ×117, openContra ×17, cyclicOrder ×8, 9 eager splits, 8 merges, checked over non-redundant traces
---
info: certify: census: substitute 74, solveAction 40, nodeEq 39, freshUnique 38, openExistsFormula 17, decomposeFormula 11, kuImplicit 9, kuUnique 8, openExistsMsg 3, chainUnique 1, openExistsAction 1, solvePremise 1; 61 substitute steps right after a source case or table entry; 320 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **NSLPK3's `nonce_secrecy`** (Tamarin: 54 steps), by `certify` over the refined entries and
the premise entries: one `solvePremise` where `RefinedEntryNonRedundant`'s plan has eleven.  With
`Elab.async false`, as there: the kernel's checks of the plan's pieces are not charged to the
goal's heartbeats. -/
theorem nonce_secrecy : Lemmas.nonce_secrecy := by
  certify

/--
info: 'Tamalean.Test.Sources.PremiseEntries.nonce_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy

end Tamalean.Test.Sources.PremiseEntries
