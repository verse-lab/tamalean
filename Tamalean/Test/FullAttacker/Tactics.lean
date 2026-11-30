module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Test.FullAttacker.FullRegistry
public import Tamalean.Test.FullAttacker.Bridge
public import Tamalean.Test.FullAttacker.Multiset
public import Tamalean.Test.FullAttacker.Xor
public import Tamalean.Test.FullAttacker.DH
public import Tamalean.Test.Spthy.MinimalSpthy
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Test.FullAttacker.FullRegistry
meta import Tamalean.Test.FullAttacker.Bridge
meta import Tamalean.Test.FullAttacker.Multiset
meta import Tamalean.Test.FullAttacker.Xor
meta import Tamalean.Test.FullAttacker.DH
meta import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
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
import all Tamalean.Core.Search.Invariant.NormalConditions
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
import all Tamalean.Examples.DH
import all Tamalean.Examples.DH.Certified
import all Tamalean.Examples.DH.Lemmas
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.DH.Modulo
import all Tamalean.Examples.DH.PossibilityLaw
import all Tamalean.Examples.DH.Properties
import all Tamalean.Examples.DH.SourcesGroup
import all Tamalean.Examples.DH.Types
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Examples.Minimal.SpthyLemmas
import all Tamalean.Examples.Minimal.TacticShowcase
import all Tamalean.Examples.Xor
import all Tamalean.Examples.Xor.AgreementTag
import all Tamalean.Examples.Xor.Carrier
import all Tamalean.Examples.Xor.ExposureLaw
import all Tamalean.Examples.Xor.FreshOrigin
import all Tamalean.Examples.Xor.Lemmas
import all Tamalean.Examples.Xor.Model
import all Tamalean.Examples.Xor.Properties
import all Tamalean.Examples.Xor.Secrecy
import all Tamalean.Examples.Xor.Traces
import all Tamalean.Test.Attacker.XorGap
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.FullAttacker.Bridge
import all Tamalean.Test.FullAttacker.DH
import all Tamalean.Test.FullAttacker.FullRegistry
import all Tamalean.Test.FullAttacker.Multiset
import all Tamalean.Test.FullAttacker.Xor
import all Tamalean.Test.Semantics.RenamingInvariance
import all Tamalean.Test.Sources.MultisetSources
import all Tamalean.Test.Spthy.MinimalSpthy
import all Tamalean.Theories.ACU
import all Tamalean.Theories.DHGroup
import all Tamalean.Theories.DHGroup.Atoms
import all Tamalean.Theories.DHGroup.Chains
import all Tamalean.Theories.DHGroup.Composable
import all Tamalean.Theories.DHGroup.Conservative
import all Tamalean.Theories.DHGroup.Deduction
import all Tamalean.Theories.DHGroup.DeductionClosure
import all Tamalean.Theories.DHGroup.DeductionOrder
import all Tamalean.Theories.DHGroup.DeductionPatterns
import all Tamalean.Theories.DHGroup.FactorInvariant
import all Tamalean.Theories.DHGroup.Factors
import all Tamalean.Theories.DHGroup.FreshNames
import all Tamalean.Theories.DHGroup.FreshSubterm
import all Tamalean.Theories.DHGroup.Heads
import all Tamalean.Theories.DHGroup.LeafAttr
import all Tamalean.Theories.DHGroup.Leaves
import all Tamalean.Theories.DHGroup.MultRestricted
import all Tamalean.Theories.DHGroup.NormalDeduction
import all Tamalean.Theories.DHGroup.Normalize
import all Tamalean.Theories.DHGroup.NormalizeSpec
import all Tamalean.Theories.DHGroup.PossCover
import all Tamalean.Theories.DHGroup.Possible
import all Tamalean.Theories.DHGroup.Signed
import all Tamalean.Theories.DHGroup.Swap
import all Tamalean.Theories.DHGroup.Theory
import all Tamalean.Theories.DHMonoid.Normalize
import all Tamalean.Theories.DHMonoid.NormalizeSpec
import all Tamalean.Theories.DHMonoid.Theory
import all Tamalean.Theories.Multiset
import all Tamalean.Theories.Multiset.Attacker
import all Tamalean.Theories.Multiset.Exposure
import all Tamalean.Theories.Multiset.LeafAttr
import all Tamalean.Theories.Multiset.Leaves
import all Tamalean.Theories.Multiset.NormalForm
import all Tamalean.Theories.Multiset.Theory
import all Tamalean.Theories.Xor
import all Tamalean.Theories.Xor.Atoms
import all Tamalean.Theories.Xor.Bag
import all Tamalean.Theories.Xor.Composable
import all Tamalean.Theories.Xor.Deduction
import all Tamalean.Theories.Xor.DeductionClosure
import all Tamalean.Theories.Xor.DeductionPatterns
import all Tamalean.Theories.Xor.Exposure
import all Tamalean.Theories.Xor.FreshSubterm
import all Tamalean.Theories.Xor.LeafAttr
import all Tamalean.Theories.Xor.Leaves
import all Tamalean.Theories.Xor.NormalDeduction
import all Tamalean.Theories.Xor.Normalize
import all Tamalean.Theories.Xor.NormalizeSpec
import all Tamalean.Theories.Xor.Swap
import all Tamalean.Theories.Xor.Theory

/-!
# The tactics on lemmas stated against the full attacker

A lemma stated against the full attacker, which also applies destructors
(`ModuloTheory.Holds registry.withDestructorConstructions φ`), is taken by the tactics to the
registry's attacker first, through the bridge
(`ModuloTheory.holds_withDestructorConstructions_iff`), and from there as any lemma over the
registry: to its non-redundant traces for `certify` and the
step tactics, over every trace for `certify_all_traces`.  The bridge applies when the model has
its requirements, which the frontend declares as an instance (`FullAttackerRequirements`), and
the formula is stuck-invariant (`TraceFormula.stuckInvariantB`).  An exists-trace lemma and the
negation of a lemma need neither: their trace against the registry's attacker is one of the full
attacker's (the inclusion).  What is checked here:

* the instances the frontend declares: the requirements of MinimalPSK, of `minimal.spthy`, of
  models with a ground equation and of models over every equational builtin, the case studies
  included, a model over xor with a ground equation among them; the parts of the check a
  registry without `pub` fails, as the frontend would report them;
* MinimalPSK's lemmas against the full attacker, by bare `certify`: nonce secrecy, injective
  agreement, `executable` by a trace, over normalized traces too, and one by
  `certify_all_traces`, one by the step tactics; what the proofs go through;
* an attack on a false lemma against the full attacker, and its negation proved; what `certify`
  says of the negation of a lemma that holds against the registry's attacker;
* every refusal, before any search, naming what fails: `KU`, a time point that no action or
  equality with a guarded time point guards, a formula that is not closed, a destructor, a
  quantifier over public names, a registry without requirements;
* a model with a ground equation, `builtins: signing`: its lemmas against the full attacker, by
  bare `certify`; and a lemma each of a model over multiset union, of LAK06 over xor, of a model
  over xor with `builtins: signing` and of `dh.spthy` over Diffie-Hellman;
* an exists-trace lemma the registry's attacker cannot satisfy and the full attacker can: the
  report of `certify`, and the trace by `witness`;
* `minimal.spthy`, read by the `.spthy` reader, which states its lemmas against the full attacker:
  a lemma written out by hand is the reader's, and is proved.

The statements here are written out (`ModuloTheory.Holds registry.withDestructorConstructions φ`);
`tamarinProperty` and the `.spthy` reader produce the same statements, which
`Tamalean/Test/FullAttacker/Frontend.lean` checks, with the lemmas of the examples.
-/

public section

namespace Tamalean.Test.FullAttacker.Tactics

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Interactive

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

/-! ## The instances the frontend declares -/

section Instances

/-- MinimalPSK's requirements, decided by the kernel when the model was declared. -/
example : FullAttackerRequirements Tamalean.Examples.Minimal.MinimalPSK.registry := inferInstance

example : (FullAttackerRequirements.requirements
      (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).destructors =
    Tamalean.Examples.Minimal.MinimalPSK.destructors := rfl

/-- So are `minimal.spthy`'s, the model the `.spthy` reader builds, and those of a model with a
ground equation, with it and without it (`baseRegistry`), whose carrier the frontend builds with
the ground equations on top (`GTheory.destructorNormal_addGround`). -/
example : FullAttackerRequirements Tamalean.Test.Spthy.MinimalExample.registry := inferInstance
example : FullAttackerRequirements Tamalean.Test.Frontend.GroundEquations.GrPair.registry :=
  inferInstance
example : FullAttackerRequirements Tamalean.Test.Frontend.GroundEquations.GrPair.baseRegistry :=
  inferInstance
example : FullAttackerRequirements Tamalean.Test.Frontend.GroundEquations.GrDestr.registry :=
  inferInstance

/-- So are those of models with an equational builtin: multiset union (with a ground equation
too), xor, Diffie-Hellman (with a ground equation too), and the two case studies, LAK06 over xor
and `dh.spthy` over Diffie-Hellman, whose signature check is a ground equation. -/
example : FullAttackerRequirements Tamalean.Test.Sources.MultisetSecrecy.registry := inferInstance
example : FullAttackerRequirements Tamalean.Test.Sources.GroundUnion.registry := inferInstance
example : FullAttackerRequirements Tamalean.Test.Frontend.Builtins.FbXor.registry := inferInstance
example : FullAttackerRequirements Tamalean.Test.Frontend.Builtins.FbDHG.registry := inferInstance
example : FullAttackerRequirements Tamalean.Test.Frontend.GroundEquations.GrDH.registry :=
  inferInstance
example : FullAttackerRequirements Tamalean.Examples.Xor.LAK06.registry := inferInstance
example : FullAttackerRequirements Tamalean.Examples.DH.DH.registry := inferInstance
example : FullAttackerRequirements Tamalean.Examples.DH.DH.baseRegistry := inferInstance

-- The check is read off the registry's shape (`okB_of_default`), the kernel deciding only what
-- reads the protocol rules and the destructor equations, for every kind of model; a model with
-- ground equations carries it over from `baseRegistry` (`okB_of_sameRules`).
open Lean Meta in
run_meta do
  for r in [``Tamalean.Examples.Minimal.MinimalPSK.registryFullAttacker,
      ``Tamalean.Test.Sources.MultisetSecrecy.registryFullAttacker,
      ``Tamalean.Test.Frontend.Builtins.FbXor.registryFullAttacker,
      ``Tamalean.Examples.Xor.LAK06.registryFullAttacker,
      ``Tamalean.Examples.DH.DH.baseRegistryFullAttacker,
      ``Tamalean.Test.Frontend.GroundEquations.GrPair.baseRegistryFullAttacker] do
    unless (← proofConstants r).contains ``DestructorConstructions.okB_of_default do
      throwError "{r} does not read the check off the registry's shape"
  for r in [``Tamalean.Examples.DH.DH.registryFullAttacker,
      ``Tamalean.Test.Frontend.GroundEquations.GrPair.registryFullAttacker] do
    unless (← proofConstants r).contains ``DestructorConstructions.okB_of_sameRules do
      throwError "{r} does not carry the check over from `baseRegistry`"

/-- So are those of a model over xor with a ground equation (`builtins: xor, signing`), with it and
without it: the layer with ground equations over xor (`Tamalean.Theories.Xor.Swap.destructorNormal_addGround`). -/
example : FullAttackerRequirements Tamalean.Test.FullAttacker.Xor.XorSig.registry :=
  inferInstance
example : FullAttackerRequirements Tamalean.Test.FullAttacker.Xor.XorSig.baseRegistry :=
  inferInstance

/-- A registry without `pub`, built by hand: the parts of `okB` it fails, as the frontend would
report them for a model it generated (`DestructorConstructions.checks`). -/
def noPubRegistry : GRuleRegistry Tamalean.Examples.Minimal.MinimalPSK.protocolSig where
  rules := Tamalean.Examples.Minimal.MinimalPSK.registry.rules.filter (·.name != "pub")
  theory := Tamalean.Examples.Minimal.MinimalPSK.registry.theory
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

/--
info: ["`pub` is a rule", "the rules are constructor-only (the registry's flag)"]
-/
#guard_msgs in
#eval ((DestructorConstructions.checks noPubRegistry
    Tamalean.Examples.Minimal.MinimalPSK.destructors).filter (!·.2)).map (·.1)

end Instances

/-! ## MinimalPSK's lemmas against the full attacker -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- **Nonce secrecy against the full attacker**, by bare `certify`: the bridge takes it to the
registry's attacker, the bridge to non-redundant traces takes it on, and the search and the kernel
do what they do for `CertifiedProofs.nonce_secrecy`. -/
theorem nonce_secrecy_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All A B s #i. Secret(A, B, s) @ #i
        ==> not (Ex #j. K(s) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)) := by
  certify

/-- **Injective agreement for the initiator, against the full attacker.** -/
theorem injective_agreement_A_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify

/-- **`executable` against the full attacker**: `certify` builds the trace against the registry's
attacker, and the inclusion lifts it. -/
theorem executable_full :
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-- The same over normalized traces (`TraceFormula.Sat`). -/
theorem executable_full_normalized :
    (TraceFormula.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩) :
      TraceFormula protocolSig).Sat registry.withDestructorConstructions := by
  certify

/-- A lemma over normalized traces (`TraceFormula.Holds`), through
`TraceFormula.holds_withDestructorConstructions_iff`. -/
theorem running_implies_fresh_full_normalized :
    (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j :
      TraceFormula protocolSig).Holds registry.withDestructorConstructions := by
  certify

/-- **By `certify_all_traces`**: the bridge to the registry's attacker, then the checker over its
every trace. -/
theorem running_implies_fresh_all_traces :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify_all_traces

/-- **By the step tactics**: `refute_enter` enters the lemma through the same bridges, and the
search closes the leaf it leaves. -/
theorem register_fresh_unique_steps :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  certify_leaf

/-! ### What the proofs go through

The bridge to the full attacker and, for `certify`, the checker over non-redundant traces; for
`certify_all_traces`, the checker over every trace; for a trace, the inclusion. -/

open Lean Meta in
run_meta do
  let check : Name → List Name → List Name → MetaM Unit := fun thm must mustNot => do
    let consts ← proofConstants thm
    -- a soundness theorem of the plan checker, or its form with graph sources, which a model's
    -- tables reach the checker as
    let mentions := fun c => consts.contains c || consts.contains (c.appendAfter "_graph")
    for c in must do
      unless mentions c do throwError "the proof of {thm} does not mention {c}"
    for c in mustNot do
      if mentions c then throwError "the proof of {thm} mentions {c}"
  for thm in [``nonce_secrecy_full, ``injective_agreement_A_full, ``register_fresh_unique_steps] do
    check thm [``ModuloTheory.holds_withDestructorConstructions_iff, ``checkLeafPlan_sound]
      [``checkLeafPlan_sound_all]
  check ``running_implies_fresh_full_normalized
    [``TraceFormula.holds_withDestructorConstructions_iff, ``checkLeafPlan_sound] []
  check ``running_implies_fresh_all_traces
    [``ModuloTheory.holds_withDestructorConstructions_iff, ``checkLeafPlan_sound_all]
    [``checkLeafPlan_sound, ``RedundancyCriteria.NonRedundant]
  check ``executable_full [``ModuloTheory.sat_withDestructorConstructions_of_sat]
    [``ModuloTheory.holds_withDestructorConstructions_iff]
  check ``executable_full_normalized [``TraceFormula.sat_withDestructorConstructions_of_sat] []

/-! ### An attack

An initiator starts a run, and no responder commits to it: against the registry's attacker, so
against the full attacker. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-- Its negation, by bare `certify`: the attack, lifted by the inclusion. -/
theorem running_without_commit_full :
    ¬ ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

open Lean Meta in
run_meta do
  let consts ← proofConstants ``running_without_commit_full
  unless consts.contains ``ModuloTheory.not_holds_withDestructorConstructions_of_not_holds do
    throwError "the attack is not lifted by the inclusion"

/-! ### No trace

When the search proves the lemma against the registry's attacker, its negation has no attack
there, and against the full attacker neither where the bridge takes the formula; where it does
not, the report says that this says nothing about the full attacker. -/

/--
error: certify: the lemma holds against the full attacker: the search found a proof of it against the registry's attacker, which the bridge to the full attacker carries over, so no trace violates it
-/
#guard_msgs in
example : ¬ ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  certify

/--
warning: certify: this lemma is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the witness evaluator does not decide its negation: it reads no guard of `?0` in `∃ ?0 ?1 #0. K(sdec(?0, ?1)) @ #0 ∧ (∀ #1. ¬K(sdec(?0, ?1)) @ #1)`.
- the atom `K(sdec(?0, ?1)) @ #0` of the lemma's negation applies the destructor `sdec`.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
---
error: certify: no trace of the registry's attacker can violate the lemma: the search found a proof of it.  That says nothing about the full attacker, which also applies destructors: the bridge to it does not apply (a term of its formula applies the destructor `sdec`, and against the full attacker such a term can be stuck), so a trace in which the attacker applies a destructor may still violate the lemma.  A trace can be supplied with `witness w`.
-/
#guard_msgs in
example : ¬ ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All m k #i. K(sdec(m, k)) @ #i ==> Ex #j. K(sdec(m, k)) @ #j) := by
  certify

/-! ### Refusals

Each before any search, naming what fails, and pointing to the statement against the registry's
attacker. -/

/--
error: certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: its formula mentions `KU`.
Against the registry's attacker the bridge to non-redundant traces does not apply either, and `certify` works over non-redundant traces only.  Either state the lemma over the registry's non-redundant traces, as `ModuloTheory.HoldsNonRedundant registry φ`, or against the registry's attacker over every trace (`ModuloTheory.Holds registry φ`), and prove it with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

/--
error: certify_all_traces: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify_all_traces` works, does not apply to it: its formula mentions `KU`.
State the lemma against the registry's attacker (`ModuloTheory.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify_all_traces

/--
error: certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: its formula has a time point that no action or equality with a guarded time point guards.
Against the registry's attacker the bridge to non-redundant traces does not apply either, and `certify` works over non-redundant traces only.  Either state the lemma over the registry's non-redundant traces, as `ModuloTheory.HoldsNonRedundant registry φ`, or against the registry's attacker over every trace (`ModuloTheory.Holds registry φ`), and prove it with `certify_all_traces`.
-/
#guard_msgs in
example :
    ModuloTheory.Holds registry.withDestructorConstructions (.allT ⟨0⟩ (.tEq ⟨0⟩ ⟨0⟩)) := by
  certify

/--
error: check: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `check` works, does not apply to it: its formula is not closed.
Against the registry's attacker the bridge to non-redundant traces does not apply either, and `check` works over non-redundant traces only.  Either state the lemma over the registry's non-redundant traces, as `ModuloTheory.HoldsNonRedundant registry φ`, or against the registry's attacker over every trace (`ModuloTheory.Holds registry φ`), and prove it with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.action (.ProtoAction .Finish []) ⟨0⟩) := by
  check (Refutation.Plan.close .contra : Refutation.Plan protocolSig)

/--
error: refute_enter: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `refute_enter` works, does not apply to it: a term of its formula applies the destructor `sdec`, and against the full attacker such a term can be stuck.
Tamarin's wellformedness check rejects such a lemma too.  State the lemma against the registry's attacker (`ModuloTheory.Holds registry φ`), and prove it there with `refute_enter`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All m k #i. K(sdec(m, k)) @ #i ==> Ex #j. K(m) @ #j) := by
  refute_enter

/--
error: certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: a term of its formula applies the destructors `fst`, `sdec`, and against the full attacker such a term can be stuck.
Tamarin's wellformedness check rejects such a lemma too.  State the lemma against the registry's attacker (`ModuloTheory.Holds registry φ`), and prove it there with `certify`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (tamarinFormula All m k #i. K(fst(sdec(m, k))) @ #i ==> Ex #j. K(sdec(m, k)) @ #j) := by
  certify

/--
error: certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: its formula has a message quantifier over public names (`$x`), which tells a stuck term from the public name the bridge swaps it with.
Tamarin's wellformedness check rejects such a lemma too.  State the lemma against the registry's attacker (`ModuloTheory.Holds registry φ`), and prove it there with `certify`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.withDestructorConstructions
    (.allM .pub ⟨0⟩
      (.allT ⟨0⟩ (.neg (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨0⟩)))) := by
  certify

/-- A registry without requirements: a definition the instances do not see through. -/
def handRegistry : GRuleRegistry protocolSig := registry

/--
error: certify: this lemma is stated against the full attacker, which also applies destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where `certify` works, does not apply to it: the model has no requirements for it (its registry has no `FullAttackerRequirements` instance, which the frontend declares for every model whose `DestructorConstructions.Requirements` the kernel decides).
State the lemma against the registry's attacker (`ModuloTheory.Holds registry φ`), and prove it there with `certify`.
-/
#guard_msgs in
example : (tamarinFormula All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
      ==> Ex #j. Fresh(n) @ #j : TraceFormula protocolSig).Holds
    handRegistry.withDestructorConstructions := by
  certify

end MinimalPSK

/-! ## A model with a ground equation

The signing model of `Bridge.lean` (`builtins: signing`, whose normalizer collapses a valid
signature check to `true`): bare `certify` proves its lemmas against the full attacker, through
the instance the frontend declared for it. -/

section Ground

open Tamalean.Test.FullAttacker.Bridge.SigModel

/-- Each key is generated once, against the full attacker. -/
theorem key_unique_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j) := by
  certify

/-- A message is signed under a key generated before, against the full attacker. -/
theorem signed_after_key_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All m k #i. Signed(m, k) @ #i ==> Ex #j. Key(k) @ #j & #j < #i) := by
  certify

end Ground

/-! ## Models over an equational builtin

The bridge covers multiset union, xor and Diffie-Hellman, with ground equations too, and the
frontend declares the requirements of such models as it does of the others.  Bare `certify`
proves a lemma of each, stated against the full attacker, through them and the model's default
sources. -/

section Builtins

open Tamalean.Test.Sources.MultisetSecrecy in
/-- **Over multiset union**: the key is secret against the full attacker. -/
theorem ms_key_secret_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% Lemmas.key_secret) := by
  certify

open Tamalean.Examples.Xor.LAK06 in
/-- **Over xor**: LAK06's `helpingSecrecy`, a key `setup` creates stays secret, against the full
attacker. -/
theorem lak_helpingSecrecy_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All k #i. Create(k) @ #i ==> not (Ex #j. K(k) @ #j)) := by
  certify

open Tamalean.Test.FullAttacker.Xor.XorSig in
/-- **Over xor with a ground equation**: in the model of `Xor.lean` that signs a sum, a message
is signed under a key generated before, against the full attacker, through the model's criteria,
normal deduction over xor among them, and its source table. -/
theorem xs_signed_after_key_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All m k #i. Signed(m, k) @ #i ==> Ex #j. Key(k) @ #j & #j < #i) := by
  certify

open Tamalean.Examples.DH in
/-- **Over Diffie-Hellman**: `dh.spthy`'s `ni_agreement_init` against the full attacker, on the
model without its ground equation, over which the case study's proofs run (`Certified.lean`). -/
theorem dh_niAgreementInit_full :
    ModuloTheory.Holds DH.baseRegistry.withDestructorConstructions
      Properties.niAgreementInitFormula := by
  certify

open Tamalean.Examples.DH in
/-- `forward_secrecy` too: its proof needs the possibility analysis's sources, which give an
honest key no source at all. -/
theorem dh_forwardSecrecy_full :
    ModuloTheory.Holds DH.baseRegistry.withDestructorConstructions
      Properties.forwardSecrecyFormula := by
  certify

-- The bridge, and the checker over non-redundant traces with the graph sources of the model
-- (multiset union, LAK06, the model over xor with a ground equation, `dh.spthy`),
-- `checkLeafPlan_sound_graph`.
open Lean Meta in
run_meta do
  for (thm, checker) in [(``ms_key_secret_full, ``checkLeafPlan_sound_graph),
      (``lak_helpingSecrecy_full, ``checkLeafPlan_sound_graph),
      (``xs_signed_after_key_full, ``checkLeafPlan_sound_graph),
      (``dh_niAgreementInit_full, ``checkLeafPlan_sound_graph),
      (``dh_forwardSecrecy_full, ``checkLeafPlan_sound_graph)] do
    let consts ← proofConstants thm
    for c in [``ModuloTheory.holds_withDestructorConstructions_iff, checker] do
      unless consts.contains c do throwError "the proof of {thm} does not mention {c}"

end Builtins

/-! ## A trace only the full attacker has

On the model that logs what it receives (`FullRegistry.lean`), "some message received is
`sdec('a', 'b')`" has a witness against the full attacker, which builds the stuck term, and none
against the registry's attacker.  `certify` searches against the registry's attacker and finds no
trace.  The end of its report is checked here (the rest is the search's): that this says nothing
about the full attacker, since the formula names a destructor.  `witness` checks the trace written
by hand against the full registry. -/

open Lean Elab Tactic in
/-- `fails_with s tac`: `tac` fails, with an error that contains `s`; the goal is left as it was. -/
elab "fails_with " s:str t:tactic : tactic => do
  let saved ← saveState
  let failed ← try evalTactic t; pure none
    catch e => pure (some (← e.toMessageData.toString))
  saved.restore
  match failed with
  | none => throwError "fails_with: the tactic succeeded"
  | some msg =>
      unless (msg.splitOn s.getString).length > 1 do
        throwError "fails_with: the error does not say{indentD s.getString}\nit says{indentD msg}"

section StuckTerm

open Tamalean.Test.FullAttacker.StuckTerm

-- `fails_with` leaves the goal as it is, by design
set_option linter.unusedTactic false in
/-- `certify` proves that no trace of the registry's attacker satisfies the formula, and says why
that is no answer for the full attacker; the trace by hand, which the kernel checks against the
full registry, proves the lemma. -/
example : ModuloTheory.Sat registry.withDestructorConstructions
    (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.and (.action (.ProtoAction .Got [.metaVar ⟨0⟩]) ⟨0⟩)
      (.mEq (.metaVar ⟨0⟩)
        (.func .sdec [.const "a", .const "b"]))))) := by
  fails_with "certify: no trace of the registry's attacker can satisfy the formula: the search \
    found a proof of its negation.  That says nothing about the full attacker, which also applies \
    destructors: the bridge to it does not apply (a term of its formula applies the destructor \
    `sdec`, and against the full attacker such a term can be stuck), so a trace in which the \
    attacker applies a destructor may still satisfy the formula.  A trace can be supplied with \
    `witness w`." certify
  witness stuckTrace

end StuckTerm

/-! ## `minimal.spthy`, as the `.spthy` reader reads it

The reader states the file's lemmas against the full attacker.  Written out by hand, such a lemma
is proved by bare `certify`, through the instance the frontend declared for the model it read. -/

section Spthy

open Tamalean.Test.Spthy.MinimalExample

/-- The reader's statement of `noninjective_agreement_A`, against the full attacker. -/
example : Lemmas.noninjective_agreement_A =
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := rfl

/-- **The lemma, written out.** -/
theorem spthy_noninjective_agreement_A_full :
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify

end Spthy

/-! ## Axioms -/

/--
info: 'Tamalean.Test.FullAttacker.Tactics.nonce_secrecy_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy_full

/--
info: 'Tamalean.Test.FullAttacker.Tactics.executable_full' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms executable_full

/--
info: 'Tamalean.Test.FullAttacker.Tactics.running_implies_fresh_all_traces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms running_implies_fresh_all_traces

/--
info: 'Tamalean.Test.FullAttacker.Tactics.spthy_noninjective_agreement_A_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spthy_noninjective_agreement_A_full

end Tamalean.Test.FullAttacker.Tactics
