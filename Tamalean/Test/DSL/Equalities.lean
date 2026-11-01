module

public import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Reuse.Lemmas
import all Tamalean.Core
import all Tamalean.Core.EngineNames
import all Tamalean.Core.FullAttacker.Bridge
import all Tamalean.Core.FullAttacker.Inclusion
import all Tamalean.Core.FullAttacker.Instance
import all Tamalean.Core.FullAttacker.Origin
import all Tamalean.Core.FullAttacker.Registry
import all Tamalean.Core.FullAttacker.RenamingInvarianceSound
import all Tamalean.Core.FullAttacker.Requirements
import all Tamalean.Core.FullAttacker.Simulation
import all Tamalean.Core.FullAttacker.Swap
import all Tamalean.Core.FullAttacker.Union
import all Tamalean.Core.ModuloE.EquationsSound
import all Tamalean.Core.ModuloE.QuotientSemantics
import all Tamalean.Core.NonRedundant.DeconstructionFirst
import all Tamalean.Core.NonRedundant.GuardedInvarianceSound
import all Tamalean.Core.NonRedundant.Known
import all Tamalean.Core.NonRedundant.Merges
import all Tamalean.Core.NonRedundant.Redundancy
import all Tamalean.Core.NonRedundant.TraceSurgery
import all Tamalean.Core.Normalized.ConstraintEvalSound
import all Tamalean.Core.Normalized.ConstraintLanguageSound
import all Tamalean.Core.Normalized.Constructible
import all Tamalean.Core.Normalized.ConstructorLaws
import all Tamalean.Core.Normalized.DeconChain
import all Tamalean.Core.Normalized.DestructorFreeSound
import all Tamalean.Core.Normalized.FormulaInstSound
import all Tamalean.Core.Normalized.FreshnessSound
import all Tamalean.Core.Normalized.GroundConservativeSound
import all Tamalean.Core.Normalized.LinearitySound
import all Tamalean.Core.Normalized.ModuloTheorySound
import all Tamalean.Core.Normalized.NodeSound
import all Tamalean.Core.Normalized.Origination
import all Tamalean.Core.Normalized.Providers
import all Tamalean.Core.Normalized.ProvidersReplay
import all Tamalean.Core.Normalized.QuotientTransfer
import all Tamalean.Core.Normalized.RegistrySound
import all Tamalean.Core.Normalized.Semantics
import all Tamalean.Core.Normalized.StandardRegistrySound
import all Tamalean.Core.Normalized.TraceEvalDecided
import all Tamalean.Core.Normalized.TraceEvalSound
import all Tamalean.Core.Normalized.TraceFormula
import all Tamalean.Core.Normalized.TraceReplay
import all Tamalean.Core.Normalized.UnionDeconstruction
import all Tamalean.Core.Normalized.WellFormed
import all Tamalean.Core.Normalized.WitnessSound
import all Tamalean.Core.Proof.Checker.DefVariantsSound
import all Tamalean.Core.Proof.Checker.EdgesSound
import all Tamalean.Core.Proof.Checker.ExploitSound
import all Tamalean.Core.Proof.Checker.InstantiateSound
import all Tamalean.Core.Proof.Checker.KdChainsSound
import all Tamalean.Core.Proof.Checker.LeafPlanCheckerSound
import all Tamalean.Core.Proof.Checker.LemmaReuseSound
import all Tamalean.Core.Proof.Checker.NodeBindingSound
import all Tamalean.Core.Proof.Checker.NodeEqSound
import all Tamalean.Core.Proof.Checker.NormalizeSound
import all Tamalean.Core.Proof.Checker.RedundancyBuiltin
import all Tamalean.Core.Proof.Checker.RedundancyCheckerSound
import all Tamalean.Core.Proof.Checker.RedundancyCommutativeSound
import all Tamalean.Core.Proof.Checker.RedundancyDeduction
import all Tamalean.Core.Proof.Checker.RedundancyDeductionCriteria
import all Tamalean.Core.Proof.Checker.RedundancyDeductionOrder
import all Tamalean.Core.Proof.Checker.RedundancyDeductionSimulation
import all Tamalean.Core.Proof.Checker.RedundancyFreshSound
import all Tamalean.Core.Proof.Checker.RedundancyNormal
import all Tamalean.Core.Proof.Checker.RedundancyPairingSound
import all Tamalean.Core.Proof.Checker.RedundancyPatternsSound
import all Tamalean.Core.Proof.Checker.RedundancyUnion
import all Tamalean.Core.Proof.Checker.RefutationCheckerSound
import all Tamalean.Core.Proof.Checker.RenameSound
import all Tamalean.Core.Proof.Checker.SolveForSound
import all Tamalean.Core.Proof.Checker.SubstituteSound
import all Tamalean.Core.Proof.Constraints.AtomDistinctSound
import all Tamalean.Core.Proof.Constraints.AtomPartitionSound
import all Tamalean.Core.Proof.Constraints.ClashCloserSound
import all Tamalean.Core.Proof.Constraints.ConstraintSound
import all Tamalean.Core.Proof.Constraints.ExpandSound
import all Tamalean.Core.Proof.Constraints.Extending
import all Tamalean.Core.Proof.Constraints.FreshTwiceSound
import all Tamalean.Core.Proof.Constraints.HeadsSound
import all Tamalean.Core.Proof.Constraints.IrreducibleSound
import all Tamalean.Core.Proof.Constraints.OpenEqualitySound
import all Tamalean.Core.Proof.Constraints.SlotClassesSound
import all Tamalean.Core.Proof.Constraints.SortedClashSound
import all Tamalean.Core.Proof.Constraints.TimeGuardSound
import all Tamalean.Core.Proof.Invariants.ACLayerAtoms
import all Tamalean.Core.Proof.Invariants.ExposureCoverSound
import all Tamalean.Core.Proof.Invariants.ExposureGraphSound
import all Tamalean.Core.Proof.Invariants.FreshOrigin
import all Tamalean.Core.Proof.Invariants.InvariantCoverSound
import all Tamalean.Core.Proof.Invariants.KeyedOriginGraphSound
import all Tamalean.Core.Proof.Invariants.KeyedOriginSound
import all Tamalean.Core.Proof.Invariants.KnowledgeAtom
import all Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
import all Tamalean.Core.Proof.Invariants.TheoryExposureSound
import all Tamalean.Core.Proof.Leaves.ACOp
import all Tamalean.Core.Proof.Leaves.Attr
import all Tamalean.Core.Proof.Leaves.Lemmas
import all Tamalean.Core.Proof.Leaves.Realize
import all Tamalean.Core.Proof.Leaves.Theory
import all Tamalean.Core.Proof.Matching.CertCheckSound
import all Tamalean.Core.Proof.Matching.Determinacy
import all Tamalean.Core.Proof.Matching.MatchDom
import all Tamalean.Core.Proof.Matching.UnifySound
import all Tamalean.Core.Proof.Matching.ValuationsBridge
import all Tamalean.Core.Proof.Sources.AtomicSourcesSound
import all Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import all Tamalean.Core.Proof.Sources.Deduction
import all Tamalean.Core.Proof.Sources.FreshSafeOnConstructorsSound
import all Tamalean.Core.Proof.Sources.GraphSourceCasesSound
import all Tamalean.Core.Proof.Sources.GraphSourceSplitSound
import all Tamalean.Core.Proof.Sources.GraphSourcesSound
import all Tamalean.Core.Proof.Sources.SourceCasesSound
import all Tamalean.Core.Proof.Sources.TheorySources
import all Tamalean.Core.Proof.Sources.TraceFacts
import all Tamalean.Core.Proof.Uniqueness.Lineage
import all Tamalean.Core.Proof.Uniqueness.LineageCheckSound
import all Tamalean.Core.Proof.Uniqueness.LinearCollisionSound
import all Tamalean.Core.Search.AttackerMoves
import all Tamalean.Core.Search.CaseSupply
import all Tamalean.Core.Search.CertifyData
import all Tamalean.Core.Search.Completeness
import all Tamalean.Core.Search.CoveredSlots
import all Tamalean.Core.Search.Driver
import all Tamalean.Core.Search.EagerMoves
import all Tamalean.Core.Search.EdgeMoves
import all Tamalean.Core.Search.EquationMoves
import all Tamalean.Core.Search.FormulaMoves
import all Tamalean.Core.Search.FormulasHold
import all Tamalean.Core.Search.FreshMoves
import all Tamalean.Core.Search.GoalReader
import all Tamalean.Core.Search.GraphProgress
import all Tamalean.Core.Search.GuardedSeed
import all Tamalean.Core.Search.GuardsMatch
import all Tamalean.Core.Search.GuardsObserved
import all Tamalean.Core.Search.Invariant.BindersOccur
import all Tamalean.Core.Search.Invariant.ChainStarts
import all Tamalean.Core.Search.Invariant.ChainsAtKD
import all Tamalean.Core.Search.Invariant.DecidedFormulas
import all Tamalean.Core.Search.Invariant.Decompositions
import all Tamalean.Core.Search.Invariant.EvalGuardSim
import all Tamalean.Core.Search.Invariant.Followed
import all Tamalean.Core.Search.Invariant.GuardSim
import all Tamalean.Core.Search.Invariant.GuardedUniversals
import all Tamalean.Core.Search.Invariant.InstanceSim
import all Tamalean.Core.Search.Invariant.KULogged
import all Tamalean.Core.Search.Invariant.NoNormalForm
import all Tamalean.Core.Search.Invariant.NodesOfRegistry
import all Tamalean.Core.Search.Invariant.Pieces
import all Tamalean.Core.Search.Invariant.RenameSim
import all Tamalean.Core.Search.Invariant.SeedRealized
import all Tamalean.Core.Search.Invariant.Shape
import all Tamalean.Core.Search.Invariant.SidesRecorded
import all Tamalean.Core.Search.Invariant.TakersCover
import all Tamalean.Core.Search.Invariant.Unified
import all Tamalean.Core.Search.Invariant.Unifiers
import all Tamalean.Core.Search.Invariants
import all Tamalean.Core.Search.LaidCriteria
import all Tamalean.Core.Search.LaidFresh
import all Tamalean.Core.Search.LaidKD
import all Tamalean.Core.Search.LaidReplay
import all Tamalean.Core.Search.LaidRules
import all Tamalean.Core.Search.LayoutSound
import all Tamalean.Core.Search.OpeningMoves
import all Tamalean.Core.Search.OrderMoves
import all Tamalean.Core.Search.ProgressMoves
import all Tamalean.Core.Search.ProvenanceMoves
import all Tamalean.Core.Search.ReachedSound
import all Tamalean.Core.Search.RealizationSound
import all Tamalean.Core.Search.Resolution
import all Tamalean.Core.Search.SearchConcrete
import all Tamalean.Core.Search.SearchInstances
import all Tamalean.Core.Search.SeedSound
import all Tamalean.Core.Search.SolvedFormSound
import all Tamalean.Core.Search.SteplessSupplied
import all Tamalean.Core.Search.UnifiedFacts
import all Tamalean.Core.Search.UniversalsHold
import all Tamalean.Core.Search.VariableWalk
import all Tamalean.Core.Theory.ACComposable
import all Tamalean.Core.Theory.ACNormalizeSpec
import all Tamalean.Core.Theory.BagCountSound
import all Tamalean.Core.Theory.Canon
import all Tamalean.Core.Theory.ClashGatedSound
import all Tamalean.Core.Theory.ClashSound
import all Tamalean.Core.Theory.DestructorAlienHead
import all Tamalean.Core.Theory.DestructorConservativeSound
import all Tamalean.Core.Theory.DestructorLayerSound
import all Tamalean.Core.Theory.DestructorMatchSound
import all Tamalean.Core.Theory.FreshSubstSound
import all Tamalean.Core.Theory.FreshSubtermSound
import all Tamalean.Core.Theory.GroundLayerSound
import all Tamalean.Core.Theory.GroupsSound
import all Tamalean.Core.Theory.LayerAtomsSound
import all Tamalean.Core.Theory.NormalizationSpecSound
import all Tamalean.Core.Theory.RTheoryFreshSound
import all Tamalean.Core.Theory.RTheorySound
import all Tamalean.Core.Theory.RootHeads
import all Tamalean.Core.Theory.SortedInsertSound
import all Tamalean.Core.Theory.SpineSpec
import all Tamalean.Core.Theory.SpineSubterm
import all Tamalean.Core.Theory.TermOrderSound
import all Tamalean.Core.Theory.TheorySound
import all Tamalean.Core.Theory.UnionNormalForm
import all Tamalean.Core.Theory.VariantsSound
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

namespace Tamalean.Test.DSL.Equalities

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-! ## The DSL -/

/-- An antecedent equality fixes `y` by `x`; the consequent is a negated equality. -/
example : (tamarinFormula All x y #i. Reveal(x) @ #i & y = h(x) ==> not (x = y) :
      TraceFormula S) =
    .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
      (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩) (.mEq (mv 1) (.func .h [mv 0])))
      (.neg (.mEq (mv 0) (mv 1)))))) := rfl

/-- Timepoint equality and ordering, and negation, in an antecedent. -/
example : (tamarinFormula All x #i #j.
        Reveal(x) @ #i & Honest(x) @ #j & not (#i = #j) & #j < #i ==> not (x = h(x)) :
      TraceFormula S) =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
      (.and (.action (.ProtoAction .Reveal [mv 0]) ⟨0⟩)
        (.and (.action (.ProtoAction .Honest [mv 0]) ⟨1⟩)
          (.and (.neg (.tEq ⟨0⟩ ⟨1⟩)) (.tLt ⟨1⟩ ⟨0⟩))))
      (.neg (.mEq (mv 0) (.func .h [mv 0])))))) := rfl

/-- The formula atom means equality modulo the theory … -/
example (dt : GDetailedTrace S) (tv : S.TermValuation) (iv : TimeValuation)
    (a b : S.GTermPattern) :
    (TraceFormula.mEq a b).evalT registry.theory dt tv iv ↔
      registry.theory.TermEq (a.eval tv) (b.eval tv) := Iff.rfl

/-- … under MinimalPSK's equations: `fst(<a, b>) = a`, and `h(a) = a` does not hold. -/
example :
    registry.theory.TermEq (.func .fst [.func .pair [.const "a", .const "b"]]) (.const "a") := by
  decide
example : ¬ registry.theory.TermEq (.func .h [.const "a"]) (.const "a") := by decide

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
    tamarinProperty
      All a b c d k #i #j. Register(a, b, k) @ #i & Register(c, d, k) @ #j ==> a = c & b = d := by
  certify

/-- Registrations of different agents never share a key: negated equalities on both sides. -/
theorem register_distinct_keys :
    tamarinProperty
      All a b c d k l #i #j.
        Register(a, b, k) @ #i & Register(c, d, l) @ #j & not (a = c) ==> not (k = l) := by
  certify

/-! ## Equalities in the antecedent -/

/-- A filter: the two keys are equal, so the registrations are one step. -/
theorem register_unique_eq :
    tamarinProperty
      All a b c d k l #i #j.
        Register(a, b, k) @ #i & Register(c, d, l) @ #j & k = l ==> #i = #j := by
  certify

/-- An equality of structured terms, decomposed into its parts. -/
theorem running_unique_eq :
    tamarinProperty
      All I R n J S m #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨J, S⟩, m⟩) @ #j
          & ⟨⟨I, R⟩, n⟩ = ⟨⟨J, S⟩, m⟩ ==> #i = #j := by
  certify

/-- Destructuring: the equality names the parts of the claim's data, which occur in no
action. -/
theorem running_implies_fresh_eq :
    tamarinProperty
      All t I R n #i. Running("R", "I", t) @ #i & t = ⟨⟨I, R⟩, n⟩ ==> Ex #j. Fresh(n) @ #j := by
  certify

/-- A timepoint equality, solved by substitution: the step of a secret claims both agents
honest.  No action guards `#j`, which the equality with the guarded `#i` fixes: the property DSL
accepts that, as Tamarin does, and so do the bridges (`TraceFormula.bridgeableB`), the one to
the full attacker and the one to non-redundant traces, which guard time points as Tamarin does
(`Tamalean.Test.Semantics.GuardedEqualities`). -/
theorem secret_step_honest :
    tamarinProperty All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j := by
  certify

/-- `certify_all_traces` takes it too, through the bridge from the full attacker, which guards its
time points as the bridge to non-redundant traces does. -/
example :
    tamarinProperty All A B s #i #j. Secret(A, B, s) @ #i & #j = #i ==> Honest(A) @ #j := by
  certify_all_traces

/-- Two `Running` claims of one step are one claim. -/
theorem running_same_step :
    tamarinProperty
      All I R n m #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨I, R⟩, m⟩) @ #j & #i = #j
          ==> n = m := by
  certify

/-! ## Reuse -/

/-- `secrecy_KU` with its secret and the attacker's knowledge joined by an equality: a filter
guard, both sides fixed by the actions.  It mentions `KU`, and is reused: it is stated against the
registry's attacker and proved over every trace, as `secrecy_KU` is
(`Tamalean/Test/Reuse/Lemmas.lean`).  Restated over `K` it is a lemma against the full attacker,
reused the same way (`secrecy_K_eq`, `Tamalean/Test/FullAttacker/Frontend.lean`). -/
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
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  certify with [secrecyKUEq]

/-- Nonce secrecy from the same lemma. -/
theorem nonce_secrecy_by_eq_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with [secrecyKUEq]

/-- `running_implies_fresh` from `running_implies_fresh_eq`: the guard's equality binds `I`,
`R`, `n` by matching `⟨⟨I, R⟩, n⟩` against the claim's data. -/
theorem running_implies_fresh_by_eq_reuse :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify with [ReusableLemma.ofFullAttacker
    (show ModuloTheory.Holds registry.withDestructorConstructions _ from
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
