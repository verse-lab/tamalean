module

public import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Reuse.Lemmas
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
import all Tamalean.Test.Reuse.Lemmas

/-!
# Equality in properties

Tamarin's formulas compare messages with `=`, meaning equality modulo the equational theory, and
timepoints with `#i = #j`, in a lemma's antecedent and in its consequent, and under `not`.  The
property DSL states them as Tamarin does: `s = t` between messages is `GTheory.TermEq` modulo the
registry's theory, the formula atom `mEq`.

* **The DSL**: what message equality, its negation, and timepoint equality and ordering in an
  antecedent elaborate to, and that `=` is equality modulo MinimalPSK's equations.
* **Consequents**: two registrations of one key are of the same pair of agents.
* **Antecedents**.  The refutation solves the goal's equalities first, as Tamarin solves the
  equations of a constraint system before any goal: a timepoint equality by substitution when
  the goal is entered, a message equality by rewriting the observations along it before the
  first step (`equationMoves`).
* **Reuse.**  An equality among the conjuncts of a lemma's antecedent is a guard, as in
  Tamarin's `formulaToGuarded`: one side of which the actions fix binds the variables of its
  other side by matching; one both sides of which are fixed is a filter the branch must prove.
  `secrecy_KU_eq`, `secrecy_KU` stated with such a filter, proves a corollary with no sources at
  all, where the search alone stops at the first attacker fact; `running_implies_fresh_eq`,
  whose equality binds the parts of a `Running` claim, is instantiated at once (the plans are
  checked to instantiate the lemmas).  An antecedent must guard its variables, as in Tamarin.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.DSL.Equalities

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-! ## The DSL -/

/-- An antecedent equality fixes `y` by `x`; the consequent is a negated equality. -/
example : (tamarinFormula All x y #i. Reveal(x) @ #i & y = h(x) ==> not (x = y) :
      TraceFormula S) =
    .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩) (.mEq (mv 1) (.func Fun.h [mv 0])))
      (.neg (.mEq (mv 0) (mv 1)))))) := rfl

/-- Timepoint equality and ordering, and negation, in an antecedent. -/
example : (tamarinFormula All x #i #j.
        Reveal(x) @ #i & Honest(x) @ #j & not (#i = #j) & #j < #i ==> not (x = h(x)) :
      TraceFormula S) =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
      (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩)
        (.and (.action (.ProtoAction .Honest [mv 0]) ⟨1⟩)
          (.and (.neg (.tEq ⟨0⟩ ⟨1⟩)) (.tLt ⟨1⟩ ⟨0⟩))))
      (.neg (.mEq (mv 0) (.func Fun.h [mv 0])))))) := rfl

/-- The formula atom means equality modulo the theory … -/
example (dt : GDetailedTrace S) (tv : S.TermValuation) (iv : TimeValuation)
    (a b : S.GTermPattern) :
    (TraceFormula.mEq a b).evalT registry.theory dt tv iv ↔
      registry.theory.TermEq (a.eval tv) (b.eval tv) := Iff.rfl

/-- … under MinimalPSK's equations: `fst(<a, b>) = a`, and `h(a) = a` does not hold. -/
example :
    registry.theory.TermEq (.func Fun.fst [.func Fun.pair [.const "a", .const "b"]]) (.const "a") := by
  decide
example : ¬ registry.theory.TermEq (.func Fun.h [.const "a"]) (.const "a") := by decide

-- An antecedent must guard every variable and timepoint of the prefix, as in Tamarin: here `y`
-- occurs in no action, and the equality that mentions it has no guarded side.
/--
error: unguarded variable(s) y in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula
  All x y z #i. Reveal(x) @ #i & y = h(z) & z = h(x) ==> Ex #j. Reveal(y) @ #j

-- A timepoint only an ordering mentions is unguarded too.
/--
error: unguarded variable(s) #j in the antecedent: as in Tamarin, every variable and timepoint
of the `All` prefix must occur in an action of the antecedent, or be fixed by an equality of the
antecedent whose other side is guarded
-/
#guard_msgs (whitespace := lax) in
example : TraceFormula S := tamarinFormula All x #i #j. Reveal(x) @ #i & #j < #i ==> Honest(x) @ #j

/-! ## A message equality in the consequent -/

/-- Two registrations of one key are of the same pair of agents. -/
theorem register_same_agents :
    model.Holds (tamarinFormula
      All a b c d k #i #j. Register(a, b, k) @ #i & Register(c, d, k) @ #j ==> a = c & b = d) := by
  certify

/-- Registrations of different agents never share a key: negated equalities on both sides. -/
theorem register_distinct_keys :
    model.Holds (tamarinFormula
      All a b c d k l #i #j.
        Register(a, b, k) @ #i & Register(c, d, l) @ #j & not (a = c) ==> not (k = l)) := by
  certify

/-! ## Equalities in the antecedent -/

/-- A filter: the two keys are equal, so the registrations are one step. -/
theorem register_unique_eq :
    model.Holds (tamarinFormula
      All a b c d k l #i #j.
        Register(a, b, k) @ #i & Register(c, d, l) @ #j & k = l ==> #i = #j) := by
  certify

/-- An equality of structured terms, decomposed into its parts. -/
theorem running_unique_eq :
    model.Holds (tamarinFormula
      All I R n J S m #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨J, S⟩, m⟩) @ #j
          & ⟨⟨I, R⟩, n⟩ = ⟨⟨J, S⟩, m⟩ ==> #i = #j) := by
  certify

/-- Destructuring: the equality names the parts of the claim's data, which occur in no
action. -/
theorem running_implies_fresh_eq :
    model.Holds (tamarinFormula
      All t I R n #i. Running("R", "I", t) @ #i & t = ⟨⟨I, R⟩, n⟩ ==> Ex #j. Fresh(n) @ #j) := by
  certify

/-- A timepoint equality, solved by substitution: the step of a secret claims both agents
honest.  No action guards `#j`, which the equality with the guarded `#i` fixes: the property DSL
accepts that, as Tamarin does, and so do the bridges (`TraceFormula.bridgeableB`), the one to
the textbook attacker and the one to non-redundant traces, which guard time points as Tamarin does
(`Tamalean.Test.Semantics.GuardedEqualities`). -/
theorem secret_step_honest :
    model.Holds
      (tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j) := by
  certify

/-- `certify_all_traces` takes it too, through the bridge from the textbook attacker, which guards
its time points as the bridge to non-redundant traces does. -/
example :
    model.Holds
      (tamarinFormula All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j) := by
  certify_all_traces

/-- Two `Running` claims of one step are one claim. -/
theorem running_same_step :
    model.Holds (tamarinFormula
      All I R n m #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨I, R⟩, m⟩) @ #j & #i = #j
          ==> n = m) := by
  certify

/-! ## Reuse -/

/-- `secrecy_KU` with its secret and the attacker's knowledge joined by an equality: a filter
guard, both sides fixed by the actions.  It mentions `KU`, and is reused: it is stated against the
registry's attacker and proved over every trace, as `secrecy_KU` is
(`Tamalean/Test/Reuse/Lemmas.lean`).  Restated over `K` it is a lemma against the textbook
attacker, reused the same way (`secrecy_K_eq`, `Tamalean/Test/Textbook/Frontend.lean`). -/
theorem secrecy_KU_eq :
    ModuloTheory.Holds registry (tamarinFormula
      All A B s t #i #j. Secret(A, B, s) @ #i & KU(t) @ #j & s = t
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify_all_traces

/-- `secrecy_KU_eq`, ready to be seeded. -/
def secrecyKUEq : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds (show ModuloTheory.Holds registry _ from secrecy_KU_eq)

/-- Seeded, the lemma's guard matches once the branch's `K(s)` is logged as `KU(s)`, and its
filter holds.  (Without it the search proves the corollary too, with the model's source tables:
`Tamalean.Test.Reuse.Lemmas.leak_needs_reveal_raw`.) -/
theorem leak_needs_reveal_eq :
    model.Holds (tamarinFormula
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r) := by
  certify with [secrecyKUEq]

/-- Nonce secrecy from the same lemma. -/
theorem nonce_secrecy_by_eq_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with [secrecyKUEq]

/-- `running_implies_fresh` from `running_implies_fresh_eq`: the guard's equality binds `I`,
`R`, `n` by matching `⟨⟨I, R⟩, n⟩` against the claim's data. -/
theorem running_implies_fresh_by_eq_reuse :
    model.Holds (tamarinFormula
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify with [ReusableLemma.ofTextbook
    ((model_holds_iff (by decide +kernel)).mp
      running_implies_fresh_eq)]

-- The last three plans use their lemma: each instantiates it (`Reduction.instantiate` occurs in
-- the plan the kernel checks).
open Lean in
run_meta do
  for n in [``leak_needs_reveal_eq, ``nonce_secrecy_by_eq_reuse,
      ``running_implies_fresh_by_eq_reuse] do
    let some v := (← getConstInfo n).value? (allowOpaque := true)
      | throwError "{n} has no proof term"
    unless v.getUsedConstants.contains ``Refutation.Reduction.instantiate do
      throwError "the plan of {n} instantiates no lemma"

#print axioms register_same_agents
#print axioms register_distinct_keys
#print axioms register_unique_eq
#print axioms running_unique_eq
#print axioms running_implies_fresh_eq
#print axioms secret_step_honest
#print axioms running_same_step
#print axioms secrecy_KU_eq
#print axioms leak_needs_reveal_eq
#print axioms nonce_secrecy_by_eq_reuse
#print axioms running_implies_fresh_by_eq_reuse

end Tamalean.Test.DSL.Equalities
