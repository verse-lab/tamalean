module

public import Tamalean.Test.Attacker.UnionGap
public import Tamalean.Test.Attacker.UnionGapBefore
public import Tamalean.Test.Attacker.XorGap
public import Tamalean.Test.Checker.Chains
public import Tamalean.Test.Checker.CheckVsCheckOpen
public import Tamalean.Test.Checker.ClashCloser
public import Tamalean.Test.Checker.ClosureRegression
public import Tamalean.Test.Checker.DefVariants
public import Tamalean.Test.Checker.Evaluated
public import Tamalean.Test.Checker.Irreducible
public import Tamalean.Test.Checker.LeafReductions
public import Tamalean.Test.Checker.MinimalPSKChecks
public import Tamalean.Test.Checker.NodeBinding
public import Tamalean.Test.Checker.NodeReaders
public import Tamalean.Test.Checker.Nodes
public import Tamalean.Test.Checker.Normalize
public import Tamalean.Test.Checker.OccursCheck
public import Tamalean.Test.Checker.OpenEquality
public import Tamalean.Test.Checker.RefutationChecker
public import Tamalean.Test.Checker.RegistryEvidence
public import Tamalean.Test.Checker.SlotClasses
public import Tamalean.Test.Checker.SolveFor
public import Tamalean.Test.Checker.SolveForXor
public import Tamalean.Test.Checker.Substitute
public import Tamalean.Test.Checker.TimeGuard
public import Tamalean.Test.DSL.Equalities
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Test.Frontend.GroundEquations
public import Tamalean.Test.Frontend.MinimalPSKSmoke
public import Tamalean.Test.Frontend.Signature
public import Tamalean.Test.Frontend.XorModel
public import Tamalean.Test.FullAttacker.FullRegistry
public import Tamalean.Test.FullAttacker.Bridge
public import Tamalean.Test.FullAttacker.Multiset
public import Tamalean.Test.FullAttacker.Xor
public import Tamalean.Test.FullAttacker.DH
public import Tamalean.Test.FullAttacker.Tactics
public import Tamalean.Test.FullAttacker.Frontend
public import Tamalean.Test.Redundancy.DeconstructionFirst
public import Tamalean.Test.Redundancy.DeductionFresh
public import Tamalean.Test.Redundancy.DeductionOrder
public import Tamalean.Test.Redundancy.DeductionOrderXor
public import Tamalean.Test.Redundancy.FreshNames
public import Tamalean.Test.Redundancy.FreshNamesXor
public import Tamalean.Test.Redundancy.GroundCriteria
public import Tamalean.Test.Redundancy.Merges
public import Tamalean.Test.Redundancy.NoIEquality
public import Tamalean.Test.Redundancy.NodeReaders
public import Tamalean.Test.Redundancy.NonRedundantTraces
public import Tamalean.Test.Redundancy.NormalConstruction
public import Tamalean.Test.Redundancy.NormalDeduction
public import Tamalean.Test.Redundancy.NormalDeductionXor
public import Tamalean.Test.Redundancy.Pairing
public import Tamalean.Test.Redundancy.UnionElements
public import Tamalean.Test.Reuse.Checker
public import Tamalean.Test.Reuse.CheckerDH
public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Test.Reuse.LemmasDH
public import Tamalean.Test.Reuse.LemmasXor
public import Tamalean.Test.Reuse.SeededResult
public import Tamalean.Test.Search.CaptureAvoiding
public import Tamalean.Test.Search.Completeness
public import Tamalean.Test.Search.DeadEnds
public import Tamalean.Test.Search.DeadEndsXor
public import Tamalean.Test.Search.DeferredChases
public import Tamalean.Test.Search.LeafMoves
public import Tamalean.Test.Search.NodeReaders
public import Tamalean.Test.Search.ProvenanceMoves
public import Tamalean.Test.Search.ReadOffGaps
public import Tamalean.Test.Search.RefutationSearch
public import Tamalean.Test.Search.ReportedTraces
public import Tamalean.Test.Search.Seed
public import Tamalean.Test.Search.SolvedCheck
public import Tamalean.Test.Search.SolvedCheckHarness
public import Tamalean.Test.Search.SolvedFormulas
public import Tamalean.Test.Semantics.CollapseCounterexample
public import Tamalean.Test.Semantics.ConstraintEval
public import Tamalean.Test.Semantics.DHNormalization
public import Tamalean.Test.Semantics.FrStep
public import Tamalean.Test.Semantics.FreshLabel
public import Tamalean.Test.Semantics.FreshLabelDH
public import Tamalean.Test.Semantics.GuardedEqualities
public import Tamalean.Test.Semantics.GuardedInvariance
public import Tamalean.Test.Semantics.Lineage
public import Tamalean.Test.Semantics.Patterns
public import Tamalean.Test.Semantics.Providers
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Semantics.WitnessChecks
public import Tamalean.Test.Sources.GraphSources
public import Tamalean.Test.Sources.InvariantGraphSources
public import Tamalean.Test.Sources.MultisetSources
public import Tamalean.Test.Sources.SeededEntry
public import Tamalean.Test.Sources.SignatureSource
public import Tamalean.Test.Sources.SourceCases
public import Tamalean.Test.Sources.SourceTables
public import Tamalean.Test.Sources.SourceUnfold
public import Tamalean.Test.Sources.SourcesUnderCriteria
public import Tamalean.Test.Spthy.DHExponent
public import Tamalean.Test.Spthy.DHExponentProduct
public import Tamalean.Test.Spthy.DeepDestructors
public import Tamalean.Test.Spthy.MinimalSpthy
public import Tamalean.Test.Spthy.SpthyReader
public import Tamalean.Test.Spthy.XorPad
public import Tamalean.Test.Tactics.GrindLeaves
public import Tamalean.Test.Tactics.GrindLeavesDH
public import Tamalean.Test.Tactics.GrindLeavesMinimal
public import Tamalean.Test.Tactics.InteractiveRefutation
public import Tamalean.Test.Tactics.NativeCheck
public import Tamalean.Test.Tactics.Priority.AesopFirst
public import Tamalean.Test.Tactics.Priority.Check
public import Tamalean.Test.Tactics.Priority.EngineFirst
public import Tamalean.Test.Theories.AlienHeadSanity
public import Tamalean.Test.Theories.DHChains
public import Tamalean.Test.Theories.DHFactorInvariant
public import Tamalean.Test.Theories.DHGroundLayer
public import Tamalean.Test.Theories.DHGroupFreshSubterm
public import Tamalean.Test.Theories.DHGroupKeys
public import Tamalean.Test.Theories.DHObstacles
public import Tamalean.Test.Theories.DHTowerClash
public import Tamalean.Test.Theories.DestructorConservative
public import Tamalean.Test.Theories.NormalizationSpec
public import Tamalean.Test.Theories.RTheoryFresh
public import Tamalean.Test.Theories.XorTheory
public import Tamalean.Theories.Multiset.LeafAttr

/-!
# The test library

Everything that pins Tamalean's behaviour down and that nothing else builds on: regression
tests, demos and tripwires of the engine and the proof library, smoke tests of the generated
models, and the tests of the frontends, the checker, the search, the tactics and lemma reuse.
`lake test` builds it; `lake build` does not.  Its folders say what is tested.
-/

public section
