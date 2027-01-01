module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Trace induction, and a lemma conjunct by conjunct

`certify by_induction` proves a lemma by Tamarin's induction: a trace that violates the lemma has
a shortest prefix that violates it, on which the lemma holds before the last position.  `certify`
refutes the step case (`Induction.stepCases`): the seed of the lemma, the hypothesis, the lemma
relativized to the positions before the last one, and the constraint `last`, and the soundness
theorem gives the lemma (`Induction.holdsNonRedundant_of_stepCases`).  A lemma that is a
conjunction at the top has one step case per conjunct, each with the hypotheses of all of them
(mutual induction).  Without the keyword, a lemma that is a conjunction at the top is proved
conjunct by conjunct.  The completeness statement of the step cases
(`certify_never_stuck_cases`) applies to `AlwaysStarts`, with and without a restriction, and to
`BothStart`: the kernel decides its conditions on the lemma.

* The manual's example (`spthy/induction_example.spthy`, Tamarin's
  `manual/code/InductionExample.spthy` with its rule `repeat` named `again`, a Lean keyword the
  reader does not take as a name): `AlwaysStarts` is proved by induction in a plan of 10 nodes,
  where Tamarin 1.12.0 takes 7 steps of the same proof, and without it the search follows `A(x)`
  back until the fuel runs out, as Tamarin loops without `[use_induction]`.  `AlwaysStartsWhenEnds` is out of fuel
  with the induction too: its guard `End(x)` occurs once in a trace, at its last step, so the
  hypothesis never applies, as the manual says of Tamarin's induction.
* Mutual induction (`spthy/induction_mutual.spthy`): each half of `BothStart` follows, at the
  hand-over before its own, from the other half's hypothesis.  `Ordered` is a conjunction proved
  conjunct by conjunct without induction, and `Runs` an exists-trace conjunction, which one trace
  proves.
* NSLPK3's sources lemma `types` (`spthy/nslpk3.spthy`, the manual's `NSLPK3.spthy` with its
  `types` restored): two conjuncts, about `KU`, so stated over the model's non-redundant traces,
  Tamarin's reading of it (`restating_non_redundant [types]`), and proved by mutual induction, the
  search ranking the step cases as Tamarin does, by its smart ranking (`Heuristic.forInduction`);
  and again from one theorem per step case (`step_case k of L`, `step_cases`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.TraceInduction

tamarin_theory_file "../Spthy/spthy/induction_example.spthy"
tamarin_theory_file "../Spthy/spthy/induction_mutual.spthy"
tamarin_theory_file "../Spthy/spthy/nslpk3.spthy" restating_non_redundant [types]

open Lean Meta Elab Tactic in
/-- Close `PrefixClosed R`, `R` a model's criteria, by instance search on the package the model's
`HasRedundancyCriteria` instance names, with its arguments at the types the package's binders
state, as `certify by_induction` finds it (`findCertificate`). -/
elab "prefix_closed" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some R ← unfoldProjInst? ty.appArg! | throwError "not the criteria of a model"
  let some inst ← Tamalean.Engine.Refutation.Checker.findCertificate
      ``Tamalean.Metatheory.RedundancyCriteria.PrefixClosed R (fuel := 0)
    | throwError "no instance of `RedundancyCriteria.PrefixClosed` for{indentExpr R}"
  g.assign inst

/-- A formula constraint that is a universal. -/
def isUniversal {Sig : Tamalean.Spec.GProtocolSignature} :
    Tamalean.Engine.Refutation.Checker.Constraint Sig → Bool
  | .formula (.allM ..) | .formula (.allT ..) => true
  | _ => false

namespace InductionExample

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

/-! ## The manual's example -/

/-- **`AlwaysStarts`, by induction**: the step case's plan takes the hypothesis at the
counterexample `Loop(x) @ #i`, as Tamarin does: `#i` is not before the last position, or `Start(x)`
occurs before it, which the negated consequent refutes.  In the first case it solves the premise
`A(x)` of `again` at `#i`: from `start`, which the negated consequent refutes, or from an earlier
`again`, whose `Loop(x)` the hypothesis takes before the last position. -/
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
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : Lemmas.AlwaysStarts := by
  certify by_induction

-- without the induction, the search follows `A(x)` back through ever earlier steps of `again`
/--
error: certify: out of fuel: this path used up the fuel bound of 26 proof steps; the search's next move there: `chase A #26`
-/
#guard_msgs (substring := true) in
example : Lemmas.AlwaysStarts := by
  certify

-- the hypothesis of `AlwaysStartsWhenEnds` never applies: the search is out of fuel as without it
/--
error: certify by_induction: the step case:
certify: out of fuel
-/
#guard_msgs (substring := true) in
example : Lemmas.AlwaysStartsWhenEnds := by
  certify by_induction

/-! ## The other entering tactics, and restrictions -/

set_option tamalean.certifyStats true in
/--
info: certify_all_traces: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over every trace
---
info: certify_all_traces: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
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

-- under restrictions: `startsOnce` holds on every prefix of a trace it holds on, so it is a formula
-- of the step case, and not part of the hypothesis; the plan is the one without it
set_option tamalean.certifyStats true in
/--
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : TraceFormula.Holds registry (TraceFormula.restricted [startsOnce]
    alwaysStartsFormula) := by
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
example : TraceFormula.Sat registry alwaysStartsFormula := by
  certify by_induction

/--
error: certify by_induction: the induction proves an all-traces lemma, and this goal is an exists-trace lemma or the negation of a lemma, which a trace proves: use `certify` without `by_induction`
-/
#guard_msgs in
example : ¬ TraceFormula.Holds registry alwaysStartsFormula := by
  certify by_induction

-- a conjunct without an action that holds on the empty trace: the base case takes it
example : TraceFormula.Holds registry
    (.and alwaysStartsFormula .tt) := by
  certify by_induction

-- a lemma that fails on the empty trace, where the induction starts
/--
error: certify by_induction: the lemma is not seen to hold on the empty trace, where the induction starts: the base case reads an action there as false and a negated one as true, and an ordering or an equation only where it holds at every valuation
-/
#guard_msgs in
example : TraceFormula.Holds registry
    (.allM .msg ⟨0⟩ (.imp (.mEq (.metaVar ⟨0⟩) (.metaVar ⟨0⟩))
      (.exT ⟨1⟩ (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨1⟩)))) := by
  certify by_induction

-- an existential time point no action guards: on the trace before the last position, a witness
-- of the hypothesis need not be a position of that trace (Tamarin takes no such formula)
/--
error: certify by_induction: the hypothesis of the lemma has an existential time point that no action at it guards: on the trace before the last position, a witness need not be a position of that trace
-/
#guard_msgs in
example : TraceFormula.Holds registry
    (.allM .msg ⟨0⟩ (.allT ⟨0⟩
      (.imp (.action (.ProtoAction .Loop [.metaVar ⟨0⟩]) ⟨0⟩) (.exT ⟨1⟩ (.tLt ⟨1⟩ ⟨0⟩))))) := by
  certify by_induction

/-- Criteria the tactics know nothing about: they keep every trace, under a name of their own,
with no proof that they keep the prefixes of the traces they keep. -/
def ownCriteria : RedundancyCriteria registry where
  NonRedundant _ := True
  eliminate dt hv := ⟨dt, hv, trivial, rfl⟩

-- a step case is a prefix of a trace the criteria keep, which they must keep too
/--
error: certify by_induction: a step case is the shortest prefix of a trace that violates the lemma, and these criteria are not known to keep the prefixes of the traces they keep (no instance of `RedundancyCriteria.PrefixClosed` for them)
  ownCriteria
-/
#guard_msgs in
example : alwaysStartsFormula.HoldsNonRedundant registry ownCriteria := by
  certify by_induction

/-! ## Where the hypotheses are in the step case

The step case is the seed of the lemma, the restrictions, the hypotheses, one per conjunct of the
lemma, and the constraint `last`: the hypotheses are the constraints before the last one
(`Induction.hypothesesIn`), which the search marks; here one, a universal. -/

example : (Induction.hypothesesIn 1
    ((Induction.stepCases [] alwaysStartsFormula).headD [])).map isUniversal = [true] := by
  decide +kernel

/-! ## The completeness statement of the step cases

The model is in the scope of the statements about `certify`, as MinimalPSK is
(`Tamalean/Test/Search/Completeness.lean`).  `certify by_induction` searches from the step case of
`AlwaysStarts`, with no lemma seeded (`Induction.certifyCase`), and the kernel decides the
conditions of the scope on the lemma (`CasesScope`), under the restriction `startsOnce` too.  The
model's criteria keep prefixes (`prefix_closed`).  So `certify by_induction` proves
`AlwaysStarts`, reports an attack on it, or runs out of fuel, whatever the fuel
(`certify_never_stuck_cases`). -/

/-- The data `certify` runs with on the model (`builtinData`): the built-in criteria's, with the
model's table and the table of its premise goals as graph sources. -/
abbrev D := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  (.ofConstruction registryFreshConstruction) registry_sourceTable registry_premiseTable

private theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  registryEvidence_eq

private theorem tableScope : TableScope registry (D.withGraphSources []) registry_sourceTable :=
  TableScope.of_scopeB evidence_eq rfl
    (fun e he => (registry_sourceTable.checked e he).checks) registry_facts.kuLogged
    (by decide +kernel) (by decide +kernel)

/-- **The carrier has the certificate** (`CarrierCertificate.of_structural`): structural,
without a table of variants or a group, argument-wise at every constructor. -/
private theorem carrierCertificate : CarrierCertificate registry :=
  .of_structural (by decide +kernel) (GTermSignature.forall_of_funSymbols (by decide +kernel))

/-- **The table of premise goals is in the scope** (`PremiseTableScope`): the kernel decides that
each entry passes the test of a premise entry (`SourceEntry.premiseScopeB`). -/
private theorem premiseTableScope :
    PremiseTableScope registry (D.withGraphSources []) registry_premiseTable :=
  ⟨registry_facts.kuLogged, rfl, by decide +kernel⟩

private theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

/-- The entries of the table of premise goals, certified as premise sources over the traces the
criteria keep. -/
private theorem premiseSources :
    ∀ g ∈ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  evidence_eq ▸ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremisesExtendOn registry _
    registry_premiseTable.checked

/-- The model's two tables as graph sources, certified over the traces the criteria keep. -/
private theorem tableSources :
    ∀ g ∈ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSources registry_sourceTable ++
        Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_append
    (evidence_eq ▸ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesExtendOn registry _
      registry_sourceTable.checked) premiseSources

private theorem modelScope : ModelScope registry D :=
  { registry_facts with
    graphSources := ⟨registry_sourceTable, tableScope, .ofTables rfl premiseTableScope
      carrierCertificate.invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => List.mem_of_elem_eq_true (by cases s; decide +kernel),
      fun a => List.mem_of_elem_eq_true (by cases a <;> decide +kernel)⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

private theorem criteriaScope :
    CriteriaScope registry D [registryPairingHead] registryDeductionOrder
      (.ofConstruction registryFreshConstruction) :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _

/-- **The step case of `AlwaysStarts` is in the scope**, without restrictions and under
`startsOnce`. -/
private theorem casesScope (Rs : List (TraceFormula protocolSig))
    (hready : Induction.casesReady Rs alwaysStartsFormula = true)
    (hcases : (Induction.stepCases Rs alwaysStartsFormula).all (fun ctx =>
      ((Induction.certifyCase ctx ([] : List (ReusableLemma registry))).toNormal
        registry.theory).seedScopeB registry.theory) = true)
    (hneg : TraceEval.decidesB registry.theory
      ((alwaysStartsFormula.restricted Rs).toNNF false) = true) :
    CasesScope registry D Rs alwaysStartsFormula [] [registryPairingHead] registryDeductionOrder
      (.ofConstruction registryFreshConstruction) where
  model := modelScope
  carrier := carrierCertificate
  criteria := criteriaScope
  ready := hready
  cases := List.all_eq_true.mp hcases
  negationDecided := hneg

example (h : Heuristic _) (H : Tamalean.Engine.Refutation.Checker.Ctx _ → List (NNFFormula _)) (fuel : Nat) :=
  certify_never_stuck_cases
  (casesScope [] (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simp)
  HasRedundancyCriteria.criteria (hR := by prefix_closed)
  tableSources rfl h H fuel "" true "attack" []

/--
info: 'Tamalean.Metatheory.Refutation.Search.certify_never_stuck_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certify_never_stuck_cases

example (h : Heuristic _) (H : Tamalean.Engine.Refutation.Checker.Ctx _ → List (NNFFormula _)) (fuel : Nat) :=
  certify_never_stuck_cases
  (casesScope [startsOnce] (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by simp)
  HasRedundancyCriteria.criteria (hR := by prefix_closed)
  tableSources rfl h H fuel "" true "attack" []

/-! ### The `.spthy` lemma

On the data `certify` builds for the model, in any order of the moves and with each step case's
induction hypotheses marked, plans for every step case prove `AlwaysStarts` on the registry's
normalized traces, the statement the model's bridge takes to the `.spthy` file's (with no
restriction, the formula under none is the formula), and under `startsOnce` on every trace it
admits (`certify_proves_lemma_cases`), with no hypothesis left but the kernel's decisions and
the model's declarations: the scope of the step cases, the model's table and the table of its
premise goals as its graph sources, and the lemma's bridges to the registry's attacker. -/

example (h : Heuristic _) (H : Tamalean.Engine.Refutation.Checker.Ctx _ → List (NNFFormula _)) (fuel : Nat) :=
  certify_proves_lemma_cases registry_mergeFacts
  (casesScope [] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  ⟨registry_sourceTable, tableScope, .ofTables rfl (.unseeded rfl) premiseSources⟩
  (by decide +kernel) (by simp)
  (heuristic := h) (hypotheses := H) fuel "" true "attack" []

/-- Plans for the step case of `AlwaysStarts` prove the lemma on the registry's normalized traces,
in any order of the moves and with the step case's induction hypotheses marked. -/
example (h : Heuristic _) (H : Tamalean.Engine.Refutation.Checker.Ctx _ → List (NNFFormula _))
    (fuel : Nat)
    (hplans : ∀ ctx ∈ Induction.stepCases [] alwaysStartsFormula, ∃ d,
      certifyData registry ((D.withHeuristic h).withHypotheses (H ctx)) [] fuel
        ((Induction.certifyCase ctx ([] : List (ReusableLemma registry))).toNormal
          registry.theory) ""
        (some ⟨(alwaysStartsFormula.restricted []).neg, true, "attack"⟩) [] = .plan d ∧
        d.leaves = []) :
    TraceFormula.Holds registry alwaysStartsFormula :=
  (certify_proves_lemma_cases registry_mergeFacts
    (casesScope [] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    ⟨registry_sourceTable, tableScope, .ofTables rfl (.unseeded rfl) premiseSources⟩
    (by decide +kernel) (by simp)
    (heuristic := h) (hypotheses := H) fuel "" true "attack" []).1 hplans

example (h : Heuristic _) (H : Tamalean.Engine.Refutation.Checker.Ctx _ → List (NNFFormula _)) (fuel : Nat) :=
  certify_proves_lemma_cases registry_mergeFacts
  (casesScope [startsOnce] (by decide +kernel) (by decide +kernel) (by decide +kernel))
  ⟨registry_sourceTable, tableScope, .ofTables rfl (.unseeded rfl) premiseSources⟩
  (by decide +kernel) (by simp)
  (heuristic := h) (hypotheses := H) fuel "" true "attack" []

/--
info: 'Tamalean.Metatheory.Refutation.Search.certify_proves_lemma_cases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms certify_proves_lemma_cases

end InductionExample

namespace InductionMutual

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

/-! ## Mutual induction, and conjunctions without induction -/

/-- **`BothStart`, by mutual induction**: one step case per half, each with the hypotheses of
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
info: certify: plan of 12 nodes, 3 leaves, all by a reflected closer: syntactic ×3, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 11 nodes, 2 leaves, all by a reflected closer: syntactic ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: instantiate 2, openExistsFormula 2, decomposeFormula 1, solveAction 1, solvePremise 1, splitNotBefore 1, substituteSlot 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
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

/-! ## The completeness statement of the step cases, for mutual induction

The model is in the scope as the manual's example is, and so are both step cases of `BothStart`,
each with the hypotheses of both halves (`certify_never_stuck_cases`). -/

/-- `BothStart` as a formula. -/
abbrev bothStartFormula : TraceFormula protocolSig :=
  .and (tamarinFormula All x #i. LoopA(x) @ #i ==> Ex #j. Start(x) @ #j)
    (tamarinFormula All x #i. LoopB(x) @ #i ==> Ex #j. Start(x) @ #j)

/-- The data `certify` runs with on the model (`builtinData`): the built-in criteria's, with the
model's table and the table of its premise goals as graph sources. -/
abbrev D := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  (.ofConstruction registryFreshConstruction) registry_sourceTable registry_premiseTable

private theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  registryEvidence_eq

private theorem tableScope : TableScope registry (D.withGraphSources []) registry_sourceTable :=
  TableScope.of_scopeB evidence_eq rfl
    (fun e he => (registry_sourceTable.checked e he).checks) registry_facts.kuLogged
    (by decide +kernel) (by decide +kernel)

/-- **The carrier has the certificate** (`CarrierCertificate.of_structural`): structural,
without a table of variants or a group, argument-wise at every constructor. -/
private theorem carrierCertificate : CarrierCertificate registry :=
  .of_structural (by decide +kernel) (GTermSignature.forall_of_funSymbols (by decide +kernel))

/-- **The table of premise goals is in the scope** (`PremiseTableScope`): the kernel decides that
each entry passes the test of a premise entry (`SourceEntry.premiseScopeB`). -/
private theorem premiseTableScope :
    PremiseTableScope registry (D.withGraphSources []) registry_premiseTable :=
  ⟨registry_facts.kuLogged, rfl, by decide +kernel⟩

private theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

/-- The entries of the table of premise goals, certified as premise sources over the traces the
criteria keep. -/
private theorem premiseSources :
    ∀ g ∈ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  evidence_eq ▸ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremisesExtendOn registry _
    registry_premiseTable.checked

/-- The model's two tables as graph sources, certified over the traces the criteria keep. -/
private theorem tableSources :
    ∀ g ∈ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSources registry_sourceTable ++
        Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_append
    (evidence_eq ▸ Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesExtendOn registry _
      registry_sourceTable.checked) premiseSources

private theorem modelScope : ModelScope registry D :=
  { registry_facts with
    graphSources := ⟨registry_sourceTable, tableScope, .ofTables rfl premiseTableScope
      carrierCertificate.invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => List.mem_of_elem_eq_true (by cases s <;> decide +kernel),
      fun a => List.mem_of_elem_eq_true (by cases a <;> decide +kernel)⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- **Both step cases of `BothStart` are in the scope** (`CasesScope`). -/
private theorem casesScope :
    CasesScope registry D [] bothStartFormula [] [registryPairingHead] registryDeductionOrder
      (.ofConstruction registryFreshConstruction) where
  model := modelScope
  carrier := carrierCertificate
  criteria := (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _
  ready := by decide +kernel
  cases := List.all_eq_true.mp (show (Induction.stepCases [] bothStartFormula).all (fun ctx =>
    ((Induction.certifyCase ctx ([] : List (ReusableLemma registry))).toNormal
      registry.theory).seedScopeB registry.theory) = true by decide +kernel)
  negationDecided := by decide +kernel

example (h : Heuristic _) (H : Tamalean.Engine.Refutation.Checker.Ctx _ → List (NNFFormula _)) (fuel : Nat) :=
  certify_never_stuck_cases casesScope (by simp)
  HasRedundancyCriteria.criteria (hR := by prefix_closed)
  tableSources rfl h H fuel "" true "attack" []

end InductionMutual

namespace NSLPK3

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

/-! ## NSLPK3's `types`, over the non-redundant traces -/

/-- NSLPK3's `types`, two universals about `KU`. -/
abbrev types : TraceFormula protocolSig :=
  .and
    (tamarinFormula All ni m1 #i. IN_R_1_ni(ni, m1) @ #i
      ==> (Ex #j. KU(ni) @ #j & #j < #i) | (Ex #j. OUT_I_1(m1) @ #j & #j < #i))
    (tamarinFormula All nr m2 #i. IN_I_2_nr(nr, m2) @ #i
      ==> (Ex #j. KU(nr) @ #j & #j < #i) | (Ex #j. OUT_R_1(m2) @ #j & #j < #i))

/-- The reader states it over the model's non-redundant traces (`restating_non_redundant`). -/
example : Lemmas.types = ModuloTheory.HoldsNonRedundant registry types := rfl

/-- Each step case has both hypotheses, before the constraint `last`. -/
example : (Induction.stepCases [] types).map (fun ctx =>
    (Induction.hypothesesIn 2 ctx).map isUniversal) = [[true, true], [true, true]] := by
  decide +kernel

/-- **`types`, by mutual induction**, over the model's non-redundant traces.  The search ranks the
step cases by the model's heuristic, Tamarin's smart ranking, with nothing of its own for the
hypothesis, as Tamarin does (`Heuristic.forInduction`): at an earlier session the instance of the
hypothesis is a disjunction, split right after the chain goals, and the `OUT_I_1` or `OUT_R_1` its
branch adds is an action, solved before the session's own `KU` goals.  The instance also leaves
`#t ≮ L`, the hypothesis's `last(#t)`, which makes `#t` the last position in one move with one
case, as Tamarin identifies `#t` with the last position (`insertLast`,
`lib/theory/src/Theory/Constraint/Solver/Reduction.hs:406-411`): plans of 36 and 38 nodes as the
search settles them (34 and 35 as the read trace slices them, the default), as
Tamarin's treatment of the hypothesis within the search's own order
(`ranked_by Heuristic.induction`) gives too.  In the search's own order
(`ranked_by Heuristic.searchOrder`) it follows the earlier sessions' `KU` goals instead, and gives
no verdict. -/
theorem typesNR : Lemmas.types := by
  certify by_induction

/--
info: 'Tamalean.Test.Tactics.TraceInduction.NSLPK3.typesNR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms typesNR

-- the second step case takes the premise entry of `St_I_1` at `I_2`, which brings `I_1` with its
-- `!Pk` premise solved: one `solvePremise` fewer than by the rules
set_option tamalean.certifyStats true in
/--
info: certify: plan of 34 nodes, 10 leaves, all by a reflected closer: timeGuardClash ×4, clashEquation ×2, cyclicOrder ×2, forbidden pattern 8 ×2, 2 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 7, openExistsFormula 6, decomposeFormula 5, solveAction 4, instantiate 3, kdBeforeKu 2, kuImplicit 2, solvePremise 2, splitNotBefore 1, substituteSlot 1; 6 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
---
info: certify: plan of 35 nodes, 10 leaves, all by a reflected closer: clashEquation ×2, timeGuardClash ×4, cyclicOrder ×2, forbidden pattern 8 ×2, 3 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 8, openExistsFormula 6, decomposeFormula 5, solveAction 4, instantiate 3, kuImplicit 3, solvePremise 3, kdBeforeKu 2, splitNotBefore 1, substituteSlot 1; 7 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry types := by
  certify by_induction

/-! ## One step case per declaration

Each step case of `types` is a theorem of its own (`step_case k of L`), entered by `refute_enter`
as `refute_enter by_induction` enters it and closed by `certify_leaf`; `step_cases` proves the
lemma from them, in any order, and names a step case with no theorem. -/

theorem types_step_1 : step_case 1 of Lemmas.types := by
  refute_enter
  certify_leaf

theorem types_step_2 : step_case 2 of Lemmas.types := by
  refute_enter
  certify_leaf

/-- **`types`, from the theorems of its step cases.** -/
theorem typesByCases : Lemmas.types := by
  step_cases [types_step_2, types_step_1]

/--
info: 'Tamalean.Test.Tactics.TraceInduction.NSLPK3.typesByCases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms typesByCases

/--
error: step_cases: step case 2 of 2 has no theorem in the list: state it as `step_case 2 of Lemmas.types` and prove it
-/
#guard_msgs in
example : Lemmas.types := by
  step_cases [types_step_1]

/-- error: step_cases: step case 1 of 2 has two theorems in the list -/
#guard_msgs in
example : Lemmas.types := by
  step_cases [types_step_1, types_step_1, types_step_2]

/-- error: step_case: the lemma has 2 step cases, numbered from 1 -/
#guard_msgs in
#check step_case 3 of Lemmas.types

/-- `types`, over the traces the criteria keep, ready to be seeded over them
(`with_nonredundant`).  Seeded into `nonce_secrecy` (Tamarin: 54 steps), the search instantiates
it at each receiving step but gives no verdict: Tamarin uses a sources lemma
to refine the sources it computes before any proof, which here is the model's table refined by
the theorem `typesNR` (`source_table with [typesNR]`, `Test/Sources/RefinedEntryNonRedundant.lean`).
-/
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
