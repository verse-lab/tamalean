module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Trace induction, and a lemma conjunct by conjunct

`certify by_induction` proves a lemma by induction on the position of the latest of its time
points: `certify` proves its step lemma (`Induction.steps`), the lemma with the induction
hypothesis, the lemma itself for every earlier instance, in its antecedent, and the soundness
theorem gives the lemma (`Induction.implies_steps`).  A lemma that is a conjunction at the top has
one step lemma per conjunct, each with the hypotheses of all of them (mutual induction).
Without the keyword, a lemma that is a conjunction at the top is proved conjunct by conjunct.

* The manual's example (`spthy/induction_example.spthy`, Tamarin's
  `manual/code/InductionExample.spthy` with its rule `repeat` named `again`, a Lean keyword the
  reader does not take as a name): `AlwaysStarts` is proved by induction in a plan of 6 nodes,
  where Tamarin 1.12.0 takes 7 steps, and without it the search follows `A(x)` back until the fuel
  runs out, as Tamarin loops without `[use_induction]`.  `AlwaysStartsWhenEnds` is out of fuel
  with the induction too: its guard `End(x)` occurs once in a trace, at its last step, so the
  hypothesis never applies, as the manual says of Tamarin's induction.
* Mutual induction (`spthy/induction_mutual.spthy`): each half of `BothStart` follows, at the
  hand-over before its own, from the other half's hypothesis.  `Ordered` is a conjunction proved
  conjunct by conjunct without induction, and `Runs` an exists-trace conjunction, which one trace
  proves.
* NSLPK3's sources lemma `types` (`spthy/nslpk3.spthy`, the manual's `NSLPK3.spthy` with its
  `types` restored): two conjuncts, about `KU`, so restated by hand over the model's non-redundant
  traces, Tamarin's reading of it, and proved by mutual induction, the search ranking what the
  hypothesis brings as Tamarin does (`Heuristic.induction`).
-/

@[expose] public section

namespace Tamalean.Test.Tactics.TraceInduction

tamarin_theory_file "../Spthy/spthy/induction_example.spthy"
tamarin_theory_file "../Spthy/spthy/induction_mutual.spthy"
tamarin_theory_file "../Spthy/spthy/nslpk3.spthy"

/-- A formula constraint that is a universal. -/
def isUniversal {Sig : Tamalean.Core.GProtocolSignature} :
    Tamalean.Core.Refutation.Checker.Constraint Sig → Bool
  | .formula (.allM ..) | .formula (.allT ..) => true
  | _ => false

namespace InductionExample

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Search

/-! ## The manual's example -/

/-- **`AlwaysStarts`, by induction**: the step lemma's plan solves `Loop(x)` at the counterexample
(`again`), its premise `A(x)` from `start`, which the negated consequent refutes, or from an
earlier `again`, whose `Loop(x)` the hypothesis takes, the ordering already decided. -/
theorem alwaysStarts : Lemmas.AlwaysStarts := by
  certify by_induction

/--
info: 'Tamalean.Test.Tactics.TraceInduction.InductionExample.alwaysStarts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alwaysStarts

set_option tamalean.certifyStats true in
/--
info: certify: plan of 6 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 1, openExistsAction 1, solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.AlwaysStarts := by
  certify by_induction

-- without the induction, the search follows `A(x)` back through ever earlier steps of `again`
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase A 1`
-/
#guard_msgs (substring := true) in
example : Lemmas.AlwaysStarts := by
  certify

-- the hypothesis of `AlwaysStartsWhenEnds` never applies: the search is out of fuel as without it
/--
error: certify by_induction: the step lemma:
certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.AlwaysStartsWhenEnds := by
  certify by_induction

/-! ## The other entering tactics, and restrictions -/

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 6 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: instantiate 1, openExistsAction 1, solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.AlwaysStarts := by
  certify_all_traces by_induction

example : Lemmas.AlwaysStarts := by
  refute_enter by_induction
  certify_leaf

/-- `AlwaysStarts` as a formula. -/
abbrev alwaysStartsFormula : TraceFormula protocolSig :=
  tamarinFormula All x #i. Loop(x) @ #i ==> Ex #j. Start(x) @ #j

/-- A restriction: a value starts once. -/
abbrev startsOnce : TraceFormula protocolSig :=
  tamarinFormula All x #i #j. Start(x) @ #i & Start(x) @ #j ==> #i = #j

-- under restrictions: the step lemma under the same restrictions, as one formula
set_option tamalean.certifyStats true in
/--
info: certify: plan of 10 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: decomposeFormula 2, instantiate 1, openExistsAction 1, openExistsFormula 1, openExistsMsg 1, solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.HoldsUnder registry.withDestructorConstructions [startsOnce]
    alwaysStartsFormula := by
  certify by_induction

-- the other statements: over normalized traces, and under restrictions over non-redundant traces
example : alwaysStartsFormula.Holds registry := by
  certify by_induction

example : ModuloTheory.HoldsNonRedundantUnder registry [startsOnce] alwaysStartsFormula := by
  certify by_induction

/-! ## Goals the induction refuses -/

/--
error: certify by_induction: the induction proves an all-traces lemma, and this goal is an exists-trace lemma or the negation of a lemma, which a trace proves: use `certify` without `by_induction`
-/
#guard_msgs in
example : ModuloTheory.Sat registry.withDestructorConstructions alwaysStartsFormula := by
  certify by_induction

/--
error: certify by_induction: the induction proves an all-traces lemma, and this goal is an exists-trace lemma or the negation of a lemma, which a trace proves: use `certify` without `by_induction`
-/
#guard_msgs in
example : ¬ ModuloTheory.Holds registry.withDestructorConstructions alwaysStartsFormula := by
  certify by_induction

/--
error: certify by_induction: the induction takes a closed lemma `∀x̄ #ī. A ⇒ C` (or `∀x̄ #ī. ¬A`) with a time point among `#ī`, or a conjunction of such lemmas, and its conjunct 2 (of 2) has no implication after its universal prefix of messages and time points
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.and alwaysStartsFormula .tt) := by
  certify by_induction

/--
error: certify by_induction: the induction takes a closed lemma `∀x̄ #ī. A ⇒ C` (or `∀x̄ #ī. ¬A`) with a time point among `#ī`, or a conjunction of such lemmas, and it has no time point in its universal prefix: there is no position to induct on
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.allM .msg ⟨0⟩
      (.imp (.exT ⟨0⟩ (.action (.ProtoAction .Loop [.metaVar ⟨0⟩]) ⟨0⟩)) .tt)) := by
  certify by_induction

/-! ## Where the hypothesis is in the step lemma's seed

The search starts from the step lemma's seed, whose hypotheses, one per conjunct of the lemma,
are the constraints before the negated consequent (`Induction.hypothesesIn`): here one, a
universal. -/

example : (Induction.hypothesesIn 1
    (Seed.seedOf ((Induction.steps alwaysStartsFormula).headD .tt))).map isUniversal = [true] := by
  decide +kernel

/-! ## The completeness statement applies

The model is in the scope of the statements about `certify`, as MinimalPSK is
(`Tamalean/Test/Search/Completeness.lean`), and so is the step lemma of `AlwaysStarts`: the kernel
decides its conditions as for any lemma.  So `certify by_induction` proves `AlwaysStarts`,
reports an attack on it, or runs out of fuel, whatever the fuel
(`certify_never_stuck_induction`). -/

/-- The data `certify` runs with on the model (`builtinData`). -/
abbrev D := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  (.ofConstruction registryFreshConstruction) registry_sourceTable

private theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  RegistryEvidence.eq_ofChecks _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem tableScope : TableScope registry (D.withGraphSources []) registry_sourceTable :=
  TableScope.of_scopeB evidence_eq rfl
    (fun e he => (registry_sourceTable.checked e he).checks) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem modelScope : ModelScope registry D where
  theory := by decide +kernel
  rules := by decide +kernel
  attacker := by decide +kernel
  inFromSend := by decide +kernel
  frFromFresh := by decide +kernel
  nameRules := by decide +kernel
  kuLogged := by decide +kernel
  kuConcluded := by decide +kernel
  frOnlyFromFr := by decide +kernel
  sides := by decide +kernel
  argwise := fun f => by cases f <;> decide +kernel
  graphSources := ⟨registry_sourceTable, tableScope, .ofTable rfl⟩
  tables := ⟨fun s => by cases s; decide +kernel, fun a => by cases a <;> decide +kernel⟩
  names := by decide +kernel
  actionsAlone := by decide +kernel

private theorem criteriaScope :
    CriteriaScope registry D [registryPairingHead] registryDeductionOrder
      (.ofConstruction registryFreshConstruction) :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)
    fun lr h => List.all_eq_true.mp (by decide +kernel) lr h).withSources _

/-- **The step lemma of `AlwaysStarts` is a lemma of the scope** (`LemmaScope`). -/
private theorem stepScope : ∀ ψ ∈ Induction.steps alwaysStartsFormula,
    LemmaScope registry D ψ [] [registryPairingHead] registryDeductionOrder
      (.ofConstruction registryFreshConstruction) := by
  intro ψ hψ
  obtain rfl := List.mem_singleton.mp hψ
  exact { model := modelScope, criteria := criteriaScope, closed := by decide +kernel,
          seed := by decide +kernel, negationDecided := by decide +kernel,
          guarded := by decide +kernel,
          sourcesCertified := ⟨registry_sourceTable, tableScope, .ofTable rfl⟩ }

example (fuel : Nat) := certify_never_stuck_induction (by decide +kernel) stepScope (by simp)
  HasRedundancyCriteria.criteria
  (G := Tamalean.Core.Refutation.Checker.SourceEntry.graphSources registry_sourceTable)
  (evidence_eq ▸ Tamalean.Core.Refutation.Checker.SourceEntry.graphSourcesExtendOn registry _
    registry_sourceTable.checked) rfl fuel "" true "attack" []

end InductionExample

namespace InductionMutual

open Tamalean.Core Tamalean.Core.Refutation

/-! ## Mutual induction, and conjunctions without induction -/

/-- **`BothStart`, by mutual induction**: one step lemma per half, each with the hypotheses of
both, the other half's taken at the hand-over before its own. -/
theorem bothStart : Lemmas.BothStart := by
  certify by_induction

/--
info: 'Tamalean.Test.Tactics.TraceInduction.InductionMutual.bothStart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bothStart

set_option tamalean.certifyStats true in
/--
info: certify: plan of 6 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 1, openExistsAction 1, solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 5 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 1, openExistsAction 1, solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.BothStart := by
  certify by_induction

-- without the induction, conjunct by conjunct: the first is out of fuel
/--
error: certify: conjunct 1 of 2:
certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.BothStart := by
  certify

/-- **`Ordered`, conjunct by conjunct**: a value starts once (`chainUnique`), and a hand-over
back follows a hand-over forth. -/
theorem ordered : Lemmas.Ordered := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 2 nodes, 1 leaf, by a reflected closer: syntactic ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: chainUnique 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 3 nodes, 1 leaf, by a reflected closer: timeGuardClash ×1, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 1, solvePremise 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.Ordered := by
  certify

/-- **`Runs`, an exists-trace conjunction, by one trace**: it is not split, both conjuncts being
about one trace. -/
theorem runs : Lemmas.Runs := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: witness of 7 steps
-/
#guard_msgs (substring := true) in
example : Lemmas.Runs := by
  certify

end InductionMutual

namespace NSLPK3

open Tamalean.Core Tamalean.Core.Refutation

/-! ## NSLPK3's `types`, restated over the non-redundant traces -/

/-- NSLPK3's `types`, two universals about `KU` (`Lemmas.types` states it over every trace of the
full attacker). -/
abbrev types : TraceFormula protocolSig :=
  .and
    (tamarinFormula All ni m1 #i. IN_R_1_ni(ni, m1) @ #i
      ==> (Ex #j. KU(ni) @ #j & #j < #i) | (Ex #j. OUT_I_1(m1) @ #j & #j < #i))
    (tamarinFormula All nr m2 #i. IN_I_2_nr(nr, m2) @ #i
      ==> (Ex #j. KU(nr) @ #j & #j < #i) | (Ex #j. OUT_R_1(m2) @ #j & #j < #i))

/-- Each step lemma's seed has both hypotheses, before its negated consequent. -/
example : (Induction.steps types).map (fun ψ =>
    (Induction.hypothesesIn 2 (Seed.seedOf ψ)).map isUniversal) =
      [[true, true], [true, true]] := by
  decide +kernel

/-- **`types`, by mutual induction**, over the model's non-redundant traces.  The search ranks what
the hypothesis brings as Tamarin does (`Heuristic.induction`, the default of `certify
by_induction`): at an earlier session it splits the instance of the hypothesis at once, and solves
the `OUT_I_1` or `OUT_R_1` its branch adds before the session's own `KU` goals.  In the search's
own order (`ranked_by Heuristic.searchOrder`) it follows the earlier sessions' `KU` goals instead,
and gives no verdict within 10 minutes, nor with only one of the two changes. -/
theorem typesNR : ModuloTheory.HoldsNonRedundant registry types := by
  certify by_induction

/--
info: 'Tamalean.Test.Tactics.TraceInduction.NSLPK3.typesNR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms typesNR

set_option tamalean.certifyStats true in
/--
info: certify: plan of 35 nodes, 14 leaves, all by a reflected closer: timeGuardClash ×2, clashEquation ×2, cyclicOrder ×2, syntactic ×8, 2 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: openExistsFormula 4, solveAction 4, decomposeFormula 3, chainStep 2, instantiate 2, kdBeforeKu 2, kuImplicit 2, solvePremise 2; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 38 nodes, 14 leaves, all by a reflected closer: clashEquation ×2, timeGuardClash ×2, cyclicOrder ×2, syntactic ×8, 3 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: openExistsFormula 4, solveAction 4, solvePremise 4, decomposeFormula 3, kuImplicit 3, chainStep 2, instantiate 2, kdBeforeKu 2; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry types := by
  certify by_induction

/-- `types`, over the traces the criteria keep, ready to be seeded over them
(`with_nonredundant`).  Seeded into `nonce_secrecy` (Tamarin: 54 steps), the search instantiates
it at each receiving step but gives no verdict within 30 minutes: Tamarin uses a sources lemma
to refine the sources it computes before any proof, which here is a source table's entry seeded
with it (`source_table … with_nonredundant`, `Test/Sources/RefinedEntryNonRedundant.lean`). -/
def typesLemma : ReusableLemma registry := ReusableLemma.ofHoldsNonRedundant typesNR

-- `certify_all_traces` refutes over every trace, where `types` is not proved, and refuses it
/--
error: reuse: the lemma
  typesLemma
holds only on the traces some redundancy criteria keep
-/
#guard_msgs (substring := true) in
example : Lemmas.nonce_secrecy := by
  certify_all_traces with [typesLemma]

end NSLPK3

end Tamalean.Test.Tactics.TraceInduction
