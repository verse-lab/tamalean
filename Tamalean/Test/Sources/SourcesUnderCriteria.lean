module

public import Tamalean.Test.Redundancy.FreshNames
meta import Tamalean.Test.Redundancy.FreshNames
import all Tamalean.Metatheory
import all Tamalean.Metatheory.EngineNames
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Inclusion
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Instance
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Origin
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Registry
import all Tamalean.Metatheory.Textbook.RenamingInvarianceSound
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Simulation
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Swap
import all Tamalean.Metatheory.Textbook.DestructorConstructions.Union
import all Tamalean.Metatheory.ModuloE.EquationsSound
import all Tamalean.Metatheory.ModuloE.QuotientSemantics
import all Tamalean.Metatheory.NonRedundant.DeconstructionFirst
import all Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
import all Tamalean.Metatheory.NonRedundant.Known
import all Tamalean.Metatheory.NonRedundant.Merges
import all Tamalean.Metatheory.NonRedundant.Redundancy
import all Tamalean.Metatheory.NonRedundant.TraceSurgery
import all Tamalean.Metatheory.Normalized.ConstraintEvalSound
import all Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import all Tamalean.Metatheory.Normalized.Constructible
import all Tamalean.Metatheory.Normalized.ConstructorLaws
import all Tamalean.Metatheory.Normalized.DeconChain
import all Tamalean.Metatheory.Normalized.DestructorFreeSound
import all Tamalean.Metatheory.Normalized.FormulaInstSound
import all Tamalean.Metatheory.Normalized.FreshnessSound
import all Tamalean.Metatheory.Normalized.LinearitySound
import all Tamalean.Metatheory.Normalized.ModuloTheorySound
import all Tamalean.Metatheory.Normalized.NodeSound
import all Tamalean.Metatheory.Normalized.Origination
import all Tamalean.Metatheory.Normalized.Providers
import all Tamalean.Metatheory.Normalized.ProvidersReplay
import all Tamalean.Metatheory.Normalized.QuotientTransfer
import all Tamalean.Metatheory.Normalized.RegistrySound
import all Tamalean.Metatheory.Normalized.Semantics
import all Tamalean.Metatheory.Normalized.StandardRegistrySound
import all Tamalean.Metatheory.Normalized.TraceEvalDecided
import all Tamalean.Metatheory.Normalized.TraceEvalSound
import all Tamalean.Metatheory.Normalized.TraceFormula
import all Tamalean.Metatheory.Normalized.TraceReplay
import all Tamalean.Metatheory.Normalized.UnionDeconstruction
import all Tamalean.Metatheory.Normalized.WellFormed
import all Tamalean.Metatheory.Normalized.WitnessSound
import all Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import all Tamalean.Metatheory.Proof.Checker.EdgesSound
import all Tamalean.Metatheory.Proof.Checker.ExploitSound
import all Tamalean.Metatheory.Proof.Checker.InstantiateSound
import all Tamalean.Metatheory.Proof.Checker.KdChainsSound
import all Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
import all Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
import all Tamalean.Metatheory.Proof.Checker.NodeBindingSound
import all Tamalean.Metatheory.Proof.Checker.NodeEqSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
import all Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyCommutativeSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeduction
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeductionCriteria
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder
import all Tamalean.Metatheory.Proof.Checker.RedundancyDeductionSimulation
import all Tamalean.Metatheory.Proof.Checker.RedundancyFreshSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyNormal
import all Tamalean.Metatheory.Proof.Checker.RedundancyPairingSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyPatternsSound
import all Tamalean.Metatheory.Proof.Checker.RedundancyUnion
import all Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import all Tamalean.Metatheory.Proof.Checker.RenameSound
import all Tamalean.Metatheory.Proof.Checker.SolveForSound
import all Tamalean.Metatheory.Proof.Checker.SubstituteSound
import all Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import all Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound
import all Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
import all Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import all Tamalean.Metatheory.Proof.Constraints.ExpandSound
import all Tamalean.Metatheory.Proof.Constraints.Extending
import all Tamalean.Metatheory.Proof.Constraints.FreshTwiceSound
import all Tamalean.Metatheory.Proof.Constraints.HeadsSound
import all Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import all Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import all Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
import all Tamalean.Metatheory.Proof.Constraints.SortedClashSound
import all Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import all Tamalean.Metatheory.Proof.Invariants.ACLayerAtoms
import all Tamalean.Metatheory.Proof.Invariants.ExposureCoverSound
import all Tamalean.Metatheory.Proof.Invariants.ExposureGraphSound
import all Tamalean.Metatheory.Proof.Invariants.FreshOrigin
import all Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound
import all Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
import all Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import all Tamalean.Metatheory.Proof.Invariants.TheoryExposureSound
import all Tamalean.Metatheory.Proof.Leaves.ACOp
import all Tamalean.Metatheory.Proof.Leaves.Attr
import all Tamalean.Metatheory.Proof.Leaves.Lemmas
import all Tamalean.Metatheory.Proof.Leaves.Realize
import all Tamalean.Metatheory.Proof.Leaves.Theory
import all Tamalean.Metatheory.Proof.Matching.CertCheckSound
import all Tamalean.Metatheory.Proof.Matching.Determinacy
import all Tamalean.Metatheory.Proof.Matching.MatchDom
import all Tamalean.Metatheory.Proof.Matching.UnifySound
import all Tamalean.Metatheory.Proof.Matching.ValuationsBridge
import all Tamalean.Metatheory.Proof.Sources.AtomicSourcesSound
import all Tamalean.Metatheory.Proof.Sources.ConsumeBridgeSound
import all Tamalean.Metatheory.Proof.Sources.Deduction
import all Tamalean.Metatheory.Proof.Sources.FreshSafeOnConstructorsSound
import all Tamalean.Metatheory.Proof.Sources.GraphSourceCasesSound
import all Tamalean.Metatheory.Proof.Sources.GraphSourcesSound
import all Tamalean.Metatheory.Proof.Sources.SourceCasesSound
import all Tamalean.Metatheory.Proof.Sources.TraceFacts
import all Tamalean.Metatheory.Proof.Uniqueness.Lineage
import all Tamalean.Metatheory.Proof.Uniqueness.LineageCheckSound
import all Tamalean.Metatheory.Proof.Uniqueness.LinearCollisionSound
import all Tamalean.Metatheory.Search.AttackerMoves
import all Tamalean.Metatheory.Search.CaseSupply
import all Tamalean.Metatheory.Search.CertifyData
import all Tamalean.Metatheory.Search.Completeness
import all Tamalean.Metatheory.Search.CoveredSlots
import all Tamalean.Metatheory.Search.Driver
import all Tamalean.Metatheory.Search.EagerMoves
import all Tamalean.Metatheory.Search.EdgeMoves
import all Tamalean.Metatheory.Search.EquationMoves
import all Tamalean.Metatheory.Search.FormulaMoves
import all Tamalean.Metatheory.Search.FormulasHold
import all Tamalean.Metatheory.Search.FreshMoves
import all Tamalean.Metatheory.Search.GoalReader
import all Tamalean.Metatheory.Search.GraphProgress
import all Tamalean.Metatheory.Search.GuardedSeed
import all Tamalean.Metatheory.Search.GuardsMatch
import all Tamalean.Metatheory.Search.GuardsObserved
import all Tamalean.Metatheory.Search.Invariant.BindersOccur
import all Tamalean.Metatheory.Search.Invariant.ChainStarts
import all Tamalean.Metatheory.Search.Invariant.ChainsAtKD
import all Tamalean.Metatheory.Search.Invariant.DecidedFormulas
import all Tamalean.Metatheory.Search.Invariant.Decompositions
import all Tamalean.Metatheory.Search.Invariant.EvalGuardSim
import all Tamalean.Metatheory.Search.Invariant.Followed
import all Tamalean.Metatheory.Search.Invariant.GuardSim
import all Tamalean.Metatheory.Search.Invariant.GuardedUniversals
import all Tamalean.Metatheory.Search.Invariant.InstanceSim
import all Tamalean.Metatheory.Search.Invariant.KULogged
import all Tamalean.Metatheory.Search.Invariant.NormalConditions
import all Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
import all Tamalean.Metatheory.Search.Invariant.Pieces
import all Tamalean.Metatheory.Search.Invariant.RenameSim
import all Tamalean.Metatheory.Search.Invariant.SeedRealized
import all Tamalean.Metatheory.Search.Invariant.Shape
import all Tamalean.Metatheory.Search.Invariant.SidesRecorded
import all Tamalean.Metatheory.Search.Invariant.TakersCover
import all Tamalean.Metatheory.Search.Invariant.Unified
import all Tamalean.Metatheory.Search.Invariant.Unifiers
import all Tamalean.Metatheory.Search.Invariants
import all Tamalean.Metatheory.Search.LaidCriteria
import all Tamalean.Metatheory.Search.LaidFresh
import all Tamalean.Metatheory.Search.LaidKD
import all Tamalean.Metatheory.Search.LaidReplay
import all Tamalean.Metatheory.Search.LaidRules
import all Tamalean.Metatheory.Search.LayoutSound
import all Tamalean.Metatheory.Search.OpeningMoves
import all Tamalean.Metatheory.Search.OrderMoves
import all Tamalean.Metatheory.Search.ProgressMoves
import all Tamalean.Metatheory.Search.ProvenanceMoves
import all Tamalean.Metatheory.Search.ReachedSound
import all Tamalean.Metatheory.Search.RealizationSound
import all Tamalean.Metatheory.Search.Resolution
import all Tamalean.Metatheory.Search.SearchConcrete
import all Tamalean.Metatheory.Search.SearchInstances
import all Tamalean.Metatheory.Search.SeedSound
import all Tamalean.Metatheory.Search.SolvedFormSound
import all Tamalean.Metatheory.Search.SteplessSupplied
import all Tamalean.Metatheory.Search.UnifiedFacts
import all Tamalean.Metatheory.Search.UniversalsHold
import all Tamalean.Metatheory.Search.VariableWalk
import all Tamalean.Metatheory.Theory.ACComposable
import all Tamalean.Metatheory.Theory.ACNormalizeSpec
import all Tamalean.Metatheory.Theory.BagCountSound
import all Tamalean.Metatheory.Theory.Canon
import all Tamalean.Metatheory.Theory.ClashGatedSound
import all Tamalean.Metatheory.Theory.ClashSound
import all Tamalean.Metatheory.Theory.DestructorAlienHead
import all Tamalean.Metatheory.Theory.DestructorConservativeSound
import all Tamalean.Metatheory.Theory.DestructorLayerSound
import all Tamalean.Metatheory.Theory.DestructorMatchSound
import all Tamalean.Metatheory.Theory.FreshSubstSound
import all Tamalean.Metatheory.Theory.FreshSubtermSound
import all Tamalean.Metatheory.Theory.GroupsSound
import all Tamalean.Metatheory.Theory.LayerAtomsSound
import all Tamalean.Metatheory.Theory.NormalizationSpecSound
import all Tamalean.Metatheory.Theory.RTheoryFreshSound
import all Tamalean.Metatheory.Theory.RTheorySound
import all Tamalean.Metatheory.Theory.RootHeads
import all Tamalean.Metatheory.Theory.SortedInsertSound
import all Tamalean.Metatheory.Theory.SpineSpec
import all Tamalean.Metatheory.Theory.SpineSubterm
import all Tamalean.Metatheory.Theory.TermOrderSound
import all Tamalean.Metatheory.Theory.TheorySound
import all Tamalean.Metatheory.Theory.UnionNormalForm
import all Tamalean.Metatheory.Theory.VariantsSound
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Redundancy.FreshNames
import all Tamalean.Test.Redundancy.Pairing
import all Tamalean.Test.Reuse.Lemmas
import all Tamalean.Metatheory.Theories.ACU
import all Tamalean.Metatheory.Theories.DHGroup
import all Tamalean.Metatheory.Theories.DHGroup.Atoms
import all Tamalean.Metatheory.Theories.DHGroup.Chains
import all Tamalean.Metatheory.Theories.DHGroup.Composable
import all Tamalean.Metatheory.Theories.DHGroup.Conservative
import all Tamalean.Metatheory.Theories.DHGroup.Deduction
import all Tamalean.Metatheory.Theories.DHGroup.DeductionClosure
import all Tamalean.Metatheory.Theories.DHGroup.DeductionOrder
import all Tamalean.Metatheory.Theories.DHGroup.DeductionPatterns
import all Tamalean.Metatheory.Theories.DHGroup.FactorInvariant
import all Tamalean.Metatheory.Theories.DHGroup.Factors
import all Tamalean.Metatheory.Theories.DHGroup.FreshNames
import all Tamalean.Metatheory.Theories.DHGroup.FreshSubterm
import all Tamalean.Metatheory.Theories.DHGroup.Heads
import all Tamalean.Metatheory.Theories.DHGroup.LeafAttr
import all Tamalean.Metatheory.Theories.DHGroup.Leaves
import all Tamalean.Metatheory.Theories.DHGroup.MultRestricted
import all Tamalean.Metatheory.Theories.DHGroup.NormalDeduction
import all Tamalean.Engine.Theory.DHGroupNormalize
import all Tamalean.Metatheory.Theories.DHGroup.NormalizeSpec
import all Tamalean.Metatheory.Theories.DHGroup.Signed
import all Tamalean.Metatheory.Theories.DHGroup.Swap
import all Tamalean.Metatheory.Theories.DHGroup.Theory
import all Tamalean.Engine.Theory.DHMonoidNormalize
import all Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import all Tamalean.Metatheory.Theories.DHMonoid.Theory
import all Tamalean.Metatheory.Theories.Multiset
import all Tamalean.Metatheory.Theories.Multiset.Attacker
import all Tamalean.Metatheory.Theories.Multiset.Exposure
import all Tamalean.Metatheory.Theories.Multiset.LeafAttr
import all Tamalean.Metatheory.Theories.Multiset.Leaves
import all Tamalean.Metatheory.Theories.Multiset.NormalForm
import all Tamalean.Metatheory.Theories.Multiset.Theory
import all Tamalean.Metatheory.Theories.Xor
import all Tamalean.Metatheory.Theories.Xor.Atoms
import all Tamalean.Metatheory.Theories.Xor.Bag
import all Tamalean.Metatheory.Theories.Xor.Composable
import all Tamalean.Metatheory.Theories.Xor.Deduction
import all Tamalean.Metatheory.Theories.Xor.DeductionClosure
import all Tamalean.Metatheory.Theories.Xor.DeductionPatterns
import all Tamalean.Metatheory.Theories.Xor.Exposure
import all Tamalean.Metatheory.Theories.Xor.FreshSubterm
import all Tamalean.Metatheory.Theories.Xor.LeafAttr
import all Tamalean.Metatheory.Theories.Xor.Leaves
import all Tamalean.Metatheory.Theories.Xor.NormalDeduction
import all Tamalean.Engine.Theory.XorNormalize
import all Tamalean.Metatheory.Theories.Xor.NormalizeSpec
import all Tamalean.Metatheory.Theories.Xor.Swap
import all Tamalean.Metatheory.Theories.Xor.Theory

/-!
# A graph source certified only under the model's redundancy criteria

A graph source's certificate is over every valid trace (`CertifiedGraphSources`, of
`GraphSource.ExtendsOn` for every trace), or over the traces a model's redundancy criteria keep
(`CertifiedGraphSourcesOn`, of `GraphSource.ExtendsOn` for `criteria.NonRedundant`).  A source of
the second kind may leave out the cases the criteria rule out, and only the tactics that work
over non-redundant traces may use it.  What is checked here, in the model whose one rule sends
`h('c')` (`FreshNames`):

* the lemma `K(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j`, over non-redundant traces.  `certify`
  proves it with the model's source tables: the `KU(h('c'))` that the sending step logs before
  it is solved by its origin (`solveAction`), whose `coerce` the fresh-names criterion closes;
* the graph source `hcByConstruction`: a logged `KU(h('c'))` was logged by its construction, the
  step of `ku_h` at the goal, from `KU('c')` logged before it.  Tamarin solves the `KU` goal by
  `c_h` alone.  Its certificate over the traces the model's criteria keep
  (`hcByConstruction_extendsOn`), from the fresh-names criterion: a `coerce` of `KD(h('c'))`
  needs a step that concludes it;
* it is not certified over every trace (`hcByConstruction_not_sound`): on the trace where the
  attacker receives `h('c')` and coerces it, the `coerce` logs `KU(h('c'))`.  With the source,
  the plan checker over every trace accepts a refutation of a context that this trace realizes,
  whose one leaf Lean's context closes, and only the hypothesis of
  `checkLeafPlan_sound_all_graph` stands between the check and a false theorem;
  `checkLeafPlan_sound_graph` applies, with the certificate above;
* in a `using` clause, in front of the model's graph sources and source tables, `certify` and the
  step tactics prove the lemma by it;
* `certify_all_traces` refuses it in a `using` clause, by name; the lemma is false over every
  trace, with a trace the kernel checks;
* a trace built from a leaf with the source's case, which the kernel checks with the criteria;
* which theorems the proof goes through, and the axioms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Sources.SourcesUnderCriteria

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Engine.Refutation.Interactive Tamalean.Metatheory.KnowledgeInvariant
  Tamalean.Engine.KnowledgeInvariant
open Tamalean.Test.Redundancy.FreshNames.FreshNamesModel

abbrev S := protocolSig

/-- The model's criteria, as the frontend declares them: pairing, fresh names, the merges and
deconstruction before construction. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

def c : S.GTerm := .const "c"
def hc : S.GTerm := .func .h [c]
def hcPat : S.GTermPattern := .func .h [c.toPattern]

/-- `All #i. K(h('c')) @ #i ==> Ex #j. KU('c') @ #j`: the attacker who sends `h('c')` knows
`'c'`.  (A formula term: the property DSL asks for a message variable in the `All` prefix.) -/
abbrev sentHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.K (.func .h [.const "c"])) ⟨0⟩)
    (.exT ⟨1⟩ (.action (.KU (.const "c")) ⟨1⟩)))

/-! ## The lemma, with the sources certified over every trace

The model's source tables are sound over every trace, so `KU(h('c'))` has two cases: the
attacker received `h('c')` from the protocol, or built it.  The first is what the fresh-names
criterion rules out: a `coerce` of the receipt's `KD(h('c'))`, which the forbidden pattern
`kdFresh` closes.  The second is the step of `ku_h`, which logs `KU(h('c'))` and has `KU('c')`
logged before it, against the negated consequent.  So `certify` proves the lemma with the
tables. -/

theorem sent_hc_derived : ModuloTheory.HoldsNonRedundant registry sentHc := by
  certify

/-- Its plan: the sending step (`solveAction`), whose premise `KU(h('c'))` is logged before it,
and the origin of that logging (`solveAction`), whose cases are those of the table's entry for
it, one closed by the forbidden pattern, the other by `KU('c')` logged before the step of
`ku_h`. -/
example : ModuloTheory.HoldsNonRedundant registry sentHc := by
  refute_enter
  guard_plan_exactly "solveAction" "solveAction"
  certify_leaf

/-! ## The source -/

/-- The steps the source keeps at the goal: those that log a `KU` of an application of `h`, the
construction `ku_h`. -/
def keepH (_ : GLawfulProtocolRule S) : S.GTermPattern → Bool
  | .func .h _ => true
  | _ => false

/-- **A logged `KU(h('c'))` was logged by its construction**: the goal `KU(h('c'))` logged at
`#0` (`kuGoal`), and one case for each step that logs a `KU` of an application of `h`, the step
at the goal with its premise `KU(?0)` logged before it (`goalStepCase`). -/
def hcByConstruction : GraphSource S where
  goal := kuGoal hcPat
  cases _ _ := some ((goalSteps registry keepH).map fun st =>
    goalStepCase registry hcPat st.2 st.1 0 1)

/-- The model's one such step is `ku_h`, logging `KU(h(?0))`. -/
example : (goalSteps registry keepH).map (fun st => (st.1.rule.name, st.2)) =
    [("ku_h", .func .h [.metaVar ⟨0⟩])] := by decide

/-! ## Its certificate over the traces the criteria keep -/

/-- `'c'` and `h('c')` are in normal form. -/
private theorem norm_c : registry.theory.normTerm c = c := by decide

private theorem norm_hc : registry.theory.normTerm hc = hc := by decide

/-- The goal's term, at any valuation: it has no variable. -/
private theorem hcPat_eval (tv : S.TermValuation) : registry.theory.normTerm (hcPat.eval tv) = hc :=
  norm_hc

/-- **On a valid trace the model's criteria keep, a step that concludes `KU(h('c'))` is the
construction `ku_h`**: no `coerce`, which would read `KD(h('c'))`, which a step concluded, and
`h('c')` has no fresh name (the fresh-names criterion); neither `pub` nor `gen_fresh`, which
conclude a name.  So a construction, and of `h`: the normalizer brings no other head to the
root. -/
theorem hc_constructed {dt : GDetailedTrace S} (htr : registry.DetailedTraces dt)
    (hn : criteria.NonRedundant dt) {p : Nat} (hp : p < dt.length)
    (hrule : (dt[p]'hp).lawfulRule ∈ registry.rules)
    (hconcl : GFact.KU hc ∈ (dt[p]'hp).conclusion) :
    (dt[p]'hp).lawfulRule.rule = AttackerRules.kuApplyRule S .h := by
  obtain ⟨axs, ps, thys, _unions, hs⟩ := registry_splitFacts.split
  have hfresh : freshNamesCriterion dt :=
    ((Builtin.nonRedundant_iff_empty (fun _ => rfl) rfl).mp hn).2.2.2.2
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨s₀, _s₁, hpre₀, htrans⟩ := hsteps.decompose hp
  have hth : (dt[p]'hp).theory = registry.theory := registry.step_theory ⟨_, hsteps⟩ hp
  rcases ku_producer hs hrule hconcl with hco | hpub | hgen | ⟨g, hnd, hku⟩
  · -- `coerce`: its premise `KD(h('c'))` was concluded by a step
    have heq : hc = coerceTerm (dt[p]'hp) := GFact.KU.inj ((coerce_mem_conclusion hco).mp hconcl)
    have hKD : GFact.KD hc ∈ s₀ := htrans.premise_avail _ (heq ▸ coerce_mem_premise hco)
    obtain ⟨q, hq, -, hcq, -, -⟩ := fact_origin hpre₀ hKD
    exact absurd (hfresh _ (List.getElem_mem hq) _ hcq) (by decide)
  · -- `pub`: a public name
    have := AttackerRules.pub_concludes_const hp hpub hconcl htrans.side
    simp [GTerm.IsConst, hc] at this
  · -- `gen_fresh`: a fresh name
    have hFr := AttackerRules.genFresh_consumes_fresh hp hgen hconcl
    have := reachable_Fr_isFresh registry registry_splitFacts.payload hpre₀
      (htrans.premise_avail _ (Multiset.mem_of_mem_filter hFr))
    simp [GTerm.IsFresh, hc] at this
  · -- a construction: of `h`
    have hconcl' := hconcl
    rw [GStep.conclusion, hku] at hconcl'
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func, List.map_map,
      Function.comp_def, GTermPattern.eval_metaVar, hth] at hconcl'
    obtain rfl : g = .h := registry_splitFacts.roots g hnd .h (by decide) _ [c] hconcl'.symm
    exact hku

/-- **The source covers its goal on the goal's names over the traces the criteria keep**: the
step that logs `KU(h('c'))` concludes it (`RegistryEvidence.kuConcluded`), so it is the step of
`ku_h` (`hc_constructed`), and its case holds (`goalStepCase_holds`). -/
theorem hcByConstruction_goalCoversOn :
    hcByConstruction.GoalCoversOn registry criteria.NonRedundant := by
  intro dt hv hn π hπ ctx u cs hcs tv iv _ hgoal
  simp only [hcByConstruction, Option.some.injEq] at hcs
  subst hcs
  -- the goal: `KU(h('c'))` logged at the use's slot
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU] at hobs
  obtain ⟨hj, hlab⟩ := hobs
  generalize hiv : iv (u.slotOf ⟨0⟩) = i at hj hlab
  obtain ⟨hi, hmem, hside, hT, p, hp, hpv⟩ := kuStep_origin (i := i) hv.1 ⟨hj, hlab⟩
  -- the step concludes it, so it is `ku_h`, whose action is `KU(h(?0))`
  have hcon : GFact.KU hc ∈ (dt[i]'hi).conclusion := GStep.mem_conclusion.mpr
    ⟨.KU p, registryEvidence.kuConcluded_sound rfl _ hmem p hp,
      by rw [hT, evalT_KU, hpv, hcPat_eval]⟩
  have hR := hc_constructed hv.1 hn hi hmem hcon
  have hpH : p = .func .h [.metaVar ⟨0⟩] := by
    rw [hR] at hp
    simpa [AttackerRules.kuApplyRule, show S.funArity Fun.h = 1 from rfl] using hp
  subst hpH
  -- its case holds
  obtain ⟨iv', hbelow, hholds⟩ := goalStepCase_holds registry hv.1 hπ (q := hcPat)
    (R := (dt[i]'hi).lawfulRule) (off := 0) (base := 1) (tv := (dt[i]'hi).valuation)
    (iv := fun x => iv (u.slotOf x)) (by decide) hi hiv rfl hT hside hp
    (by rw [hpv, hcPat_eval, hcPat_eval]) (fun x _ => by simp only [Nat.zero_add])
  refine ⟨_, List.mem_map.mpr ⟨((dt[i]'hi).lawfulRule, .func .h [.metaVar ⟨0⟩]),
    List.mem_flatMap.mpr ⟨_, hmem, List.mem_filterMap.mpr ⟨_, hp, rfl⟩⟩, rfl⟩,
    (dt[i]'hi).valuation, iv', fun m hm => ?_, fun x hx => ?_, hholds⟩
  · -- the goal has no metavariable
    have := lt_of_lt_ctxTermCeil_kuGoal (b := 0) (q := hcPat) (by decide) hm
    omega
  · obtain rfl := eq_of_lt_ctxSlotCeil_kuGoal hx
    exact hbelow ⟨0⟩ (by decide)

/-- **The certificate of `hcByConstruction` over the traces the model's criteria keep.** -/
theorem hcByConstruction_extendsOn : hcByConstruction.ExtendsOn registry criteria.NonRedundant :=
  GraphSource.extendsOn_of_goalCoversOn hcByConstruction_goalCoversOn

/-! ## It is not certified over every trace

A plan check reads the graph sources as data, and no certificate: with `hcByConstruction` the plan
checker over every trace accepts a refutation of a context that a valid trace realizes, and Lean's
context closes its one leaf.  What keeps a false theorem out is the hypothesis of the checker's
soundness theorem: `checkLeafPlan_sound_all_graph` takes the certificate over every trace, which
this source does not have, and `checkLeafPlan_sound_graph` the certificate over the traces the
criteria keep, which it has. -/

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The protocol sends `h('c')`; the attacker receives it and coerces it: the `coerce` logs
`KU(h('c'))`, and no step logs `KU('c')`. -/
private def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(Publish, vals []),
   (AttackerRules.irecv S, vals [hc]),
   (AttackerRules.coerce S, vals [hc])]

def dt : GDetailedTrace S := registry.traceOf received

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- `KU(h('c'))` logged at `#0`, and `KU('c')` logged nowhere. -/
def refutedCtx : Ctx S :=
  [Constraint.observed (.KU hcPat) ⟨0⟩,
    .formula (.allT ⟨1⟩ (.atom false (.action (.KU (c.toPattern)) ⟨1⟩)))]

/-- Where `KU(h('c'))` came from, by the source's one case: one leaf. -/
private def refutation : LeafPlan S :=
  .reduce (.solveAction ⟨0⟩ (.KU hcPat)) [.leaf .lean]

/-- The data of the checker over every trace, with the source. -/
abbrev allData : CriteriaData S :=
  (RedundancyCriteria.none (registry := registry)).checkerData.withGraphSources [hcByConstruction]

/-- The leaf: the step of `ku_h` at `#0`, its premise `KU(?0)` logged at `#2` before it, `h(?0)`
the goal's `h('c')`, and `KU('c')` logged nowhere. -/
private def refutedLeaf : Ctx S :=
  [.node ⟨0⟩ ⟨AttackerRules.kuApply S .h (by decide), [.metaVar ⟨0⟩]⟩,
    .observed (.KU (.func .h [.metaVar ⟨0⟩])) ⟨0⟩, .observed (.KU (.metaVar ⟨0⟩)) ⟨2⟩,
    .ltIdx ⟨2⟩ ⟨0⟩, .eqTerm hcPat (.func .h [.metaVar ⟨0⟩])] ++ refutedCtx

/-- The plan checker over every trace accepts the plan against the source, with that leaf… -/
private theorem refutation_checks :
    checkLeafPlan registry allData refutedCtx refutation = some [refutedLeaf] := by decide

/-- …which the open comparison closes (`rclose`), on every trace: `KU(?0)` logged, `?0` is `'c'`,
and `KU('c')` logged nowhere… -/
private theorem refutedLeaf_not_realized (dt : GDetailedTrace S) :
    CtxRealized registry dt refutedLeaf → False := by
  rclose

/-- …and the trace on which the attacker receives `h('c')` and coerces it realizes the context:
the `coerce` at `#2` logs `KU(h('c'))`, and no step logs `KU('c')`. -/
theorem refutedCtx_realized : CtxRealized registry dt refutedCtx := by
  have hno : ∀ k (hk : k < dt.length), GAction.KU c ∉ dt[k].label := by decide
  refine CtxRealized.of_trace dt_valid.1 (fun _ => .const "") (fun _ => 2) fun _ => ?_
  intro x hx
  simp only [refutedCtx, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      evalT_actKU, hcPat_eval]
    exact ⟨by decide, by decide⟩
  · intro k ⟨hk, hlab⟩
    rw [evalT_actKU, GTerm.eval_toPattern, norm_c] at hlab
    exact hno k hk hlab

/-- **`hcByConstruction` is not certified over every trace**: with that certificate,
`checkLeafPlan_sound_all_graph` would refute the context the trace above realizes. -/
theorem hcByConstruction_not_sound : ¬ hcByConstruction.ExtendsOn registry fun _ => True :=
  fun h => checkLeafPlan_sound_all_graph registry
    [hcByConstruction] (by simp only [List.mem_singleton, forall_eq]; exact h) dt_valid refutation
    refutedCtx [refutedLeaf] refutation_checks
    (by simp only [List.mem_singleton, forall_eq]; exact refutedLeaf_not_realized dt)
    refutedCtx_realized

/-- Over the traces the criteria keep, the same plan refutes the context, by
`checkLeafPlan_sound_graph` with the source's certificate over them. -/
theorem refutedCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt refutedCtx :=
  checkLeafPlan_sound_graph registry criteria [hcByConstruction]
    (by simp only [List.mem_singleton, forall_eq]; exact hcByConstruction_extendsOn) hv hn
    refutation refutedCtx [refutedLeaf] (by decide)
    (by simp only [List.mem_singleton, forall_eq]; exact refutedLeaf_not_realized dt)

/-! ## In a `using` clause, it is used over non-redundant traces

A `using` clause adds handwritten graph sources in front of the model's graph sources and source
tables, with their certificate for the model's criteria (`CertifiedGraphSourcesOn`).  `certify`
and the step tactics then solve the attacker's knowledge of `h('c')` by it first. -/

section Registered

/- `hcByConstruction` is this file's: its cases are a function of this file, which no library
precompiles, so the searches that use it run it interpreted, which the check of the test library
refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false

local instance : CertifiedGraphSourcesOn registry criteria.NonRedundant [hcByConstruction] :=
  ⟨by simp only [List.mem_singleton, forall_eq]; exact hcByConstruction_extendsOn⟩

/-- **The attacker who sends `h('c')` knows `'c'`, over non-redundant traces**, by `certify` with
the source: the `KU(h('c'))` logged before the sending step has the one case of
`hcByConstruction`, the step of `ku_h`, whose `KU('c')`, logged before it, contradicts the
negated consequent. -/
theorem sent_hc : ModuloTheory.HoldsNonRedundant registry sentHc := by
  certify using [hcByConstruction]

/-- The same by the step tactics, with the same source: `chase KU` leaves the one case. -/
theorem sent_hc_steps : ModuloTheory.HoldsNonRedundant registry sentHc := by
  refute_enter using [hcByConstruction]
  origin K using [hcByConstruction]
  chase KU using [hcByConstruction]
  chase using [hcByConstruction]

/-- A `using` clause takes graph sources of either certificate, also appended: here the source
in front of the model's own graph sources, certified over every trace. -/
theorem sent_hc_using : ModuloTheory.HoldsNonRedundant registry sentHc := by
  certify using [hcByConstruction] ++ DefaultGraphSources.sources (registry := registry)

/-! ## Over every trace it is refused

Over every trace the lemma is false: the attacker receives `h('c')`, coerces it and sends it.
`certify_all_traces` proves a lemma over every trace, so it refuses the source in a `using`
clause, before any search: with it the search would close the lemma.
What stops a proof that slipped through is the statement of `checkLeafPlan_sound_all_graph`,
which takes `∀ g ∈ S, g.ExtendsOn registry fun _ => True`. -/

/-- **Over every trace the lemma is false**: the kernel checks the trace. -/
theorem sent_hc_fails : ¬ ModuloTheory.Holds registry sentHc := by
  witness Witness.ofNamed registry
    [("Publish", []), ("irecv", [hc]), ("coerce", [hc]), ("isend", [hc])]

/-- Without a `using` clause, `certify_all_traces` searches with the model's table over every
trace, and fails: the lemma is false over every trace. -/
example : True := by
  fail_if_success
    have : ModuloTheory.Holds registry sentHc := by
      certify_all_traces
  trivial

/--
error: certify_all_traces: these graph sources are certified only under the model's redundancy
criteria, that is, over its non-redundant traces (`CertifiedGraphSourcesOn`):
  [hcByConstruction]
`certify_all_traces` refutes this goal over every trace, where it takes sources certified over every
trace (`CertifiedGraphSources`): a case these sources leave out may be the one a redundant trace
takes.  Leave them out, or prove the lemma over non-redundant traces.
-/
#guard_msgs in
example : ModuloTheory.Holds registry sentHc := by
  certify_all_traces using [hcByConstruction]

-- Of an appended list, the message names the part certified only under the criteria.
/--
error: certify_all_traces: these graph sources are certified only under the model's redundancy
criteria, that is, over its non-redundant traces (`CertifiedGraphSourcesOn`):
  [hcByConstruction]
`certify_all_traces` refutes this goal over every trace, where it takes sources certified over every
trace (`CertifiedGraphSources`): a case these sources leave out may be the one a redundant trace
takes.  Leave them out, or prove the lemma over non-redundant traces.
-/
#guard_msgs in
example : ModuloTheory.Holds registry sentHc := by
  certify_all_traces using [hcByConstruction] ++ DefaultGraphSources.sources (registry := registry)

/-! ### By hand over every trace

`refute_enter all_traces` enters the lemma over every trace, as one over the traces no criteria
keep.  The step tactics there read the graph sources certified over every trace only, as
`certify_all_traces` does: they refuse the source in a `using` clause by name, before any search,
and with the model's sources alone they do not prove the lemma, which is false there. -/

/--
error: certify_leaf: these graph sources are certified only under the model's redundancy criteria,
that is, over its non-redundant traces (`CertifiedGraphSourcesOn`):
  [hcByConstruction]
`certify_leaf` refutes this goal over every trace, where it takes sources certified over every trace
(`CertifiedGraphSources`): a case these sources leave out may be the one a redundant trace
takes.  Leave them out, or prove the lemma over non-redundant traces.
-/
#guard_msgs (drop info, error) in
example : ModuloTheory.Holds registry sentHc := by
  refute_enter all_traces
  certify_leaf using [hcByConstruction]

/--
error: chase: these graph sources are certified only under the model's redundancy criteria, that
is, over its non-redundant traces (`CertifiedGraphSourcesOn`):
  [hcByConstruction]
`chase` refutes this goal over every trace, where it takes sources certified over every trace
(`CertifiedGraphSources`): a case these sources leave out may be the one a redundant trace
takes.  Leave them out, or prove the lemma over non-redundant traces.
-/
#guard_msgs (drop info, error) in
example : ModuloTheory.Holds registry sentHc := by
  refute_enter all_traces
  chase using [hcByConstruction] ++ DefaultGraphSources.sources (registry := registry)

/-- With the model's sources, over every trace, the steps do not prove it. -/
example : True := by
  fail_if_success
    have : ModuloTheory.Holds registry sentHc := by
      refute_enter all_traces
      certify_leaf
  trivial

/-! ## A trace built from a leaf with the source's case

`certify` builds a trace from an open leaf; with the source, the leaf's `KU(h('c'))` is the step
of `ku_h`, and its `KU('c')` that of `pub`: the trace below builds `h('c')` by `pub` and `ku_h`,
with no `Publish`, as the search with the model's source tables alone does (the example after the
section, without the source).  The kernel checks the trace, and the model's criteria on it. -/

/-- `All #i. K(h('c')) @ #i ==> F`: the attacker never sends `h('c')`.  False. -/
abbrev neverSent : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.K (.func .h [.const "c"])) ⟨0⟩) .ff)

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the
kernel checked that it is a trace of the model that violates the lemma's formula and passes the
model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. pub: [] --[KU($c)]-> [KU($c)]
  1. ku_h: [KU($c)] --[KU(h($c))]-> [KU(h($c))]
  2. isend: [KU(h($c))] --[K(h($c))]-> [In(h($c))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant registry neverSent := by
  certify using [hcByConstruction]

/-- The same trace proves the negation, and an exists-trace lemma, over non-redundant traces. -/
theorem neverSent_fails : ¬ ModuloTheory.HoldsNonRedundant registry neverSent := by
  certify using [hcByConstruction]

theorem sends_hc : ModuloTheory.SatNonRedundant registry
    (.exT ⟨0⟩ (.action (.K (.func .h [.const "c"])) ⟨0⟩)) := by
  certify using [hcByConstruction]

end Registered

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the
kernel checked that it is a trace of the model that violates the lemma's formula and passes the
model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. pub: [] --[KU($c)]-> [KU($c)]
  1. ku_h: [KU($c)] --[KU(h($c))]-> [KU(h($c))]
  2. isend: [KU(h($c))] --[K(h($c))]-> [In(h($c))]
-/
#guard_msgs in
-- Without the source, the tables' case that the attacker received `h('c')` has the receipt's
-- `KD(h('c'))`, which the fresh-names criterion closes: the leaf's `KU(h('c'))` is built, as with
-- the source.
example : ModuloTheory.HoldsNonRedundant registry neverSent := by
  certify

/-! ## What the proofs go through -/

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private meta partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

open Lean in
/-- A soundness theorem of the plan checker, with its forms for a plan checked in pieces with a
frame (`tamalean.settle "slice"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

-- The checker over non-redundant traces with graph sources, with the certificate over the
-- criteria's traces for the source of the `using` clause, part by part of an appended list;
-- never the checker over every trace.
run_meta do
  for thm in [``sent_hc, ``sent_hc_steps, ``sent_hc_using] do
    let consts ← proofConstants thm
    unless consts.contains ``CertifiedGraphSourcesOn.extendsOnOn do
      throwError "the proof of {thm} does not mention CertifiedGraphSourcesOn.extendsOnOn"
    unless (withFramed ``checkLeafPlan_sound_graph).any consts.contains ||
        consts.contains ``checkReductionG_step do
      throwError "the proof of {thm} does not go through the checker over non-redundant traces"
    if (withFramed ``checkLeafPlan_sound_all_graph ++ withFramed ``checkLeafPlan_sound_all).any
        consts.contains then
      throwError "the proof of {thm} goes through the checker over every trace"

run_meta do
  unless (← proofConstants ``sent_hc_using).contains ``GraphSource.extendsOn_append do
    throwError "the proof of sent_hc_using does not mention GraphSource.extendsOn_append"

-- Lean's axioms only.
run_meta do
  for thm in [``sent_hc, ``sent_hc_steps, ``sent_hc_using, ``sent_hc_fails, ``neverSent_fails,
      ``sends_hc, ``hc_constructed, ``hcByConstruction_goalCoversOn,
      ``hcByConstruction_extendsOn, ``hcByConstruction_not_sound, ``refutedCtx_realized,
      ``refutedCtx_not_realized,
      ``Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_of_goalCoversOn,
      ``Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_append,
      ``Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_graph,
      ``Tamalean.Metatheory.Refutation.Checker.checkReductionG_step,
      ``Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_all_graph] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Test.Sources.SourcesUnderCriteria.sent_hc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sent_hc

/--
info: 'Tamalean.Test.Sources.SourcesUnderCriteria.hcByConstruction_extendsOn' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hcByConstruction_extendsOn

/--
info: 'Tamalean.Test.Sources.SourcesUnderCriteria.hcByConstruction_not_sound' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hcByConstruction_not_sound

/--
info: 'Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_graph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_graph

end Tamalean.Test.Sources.SourcesUnderCriteria
