import Tamalean.Test.Attacker.UnionGap
import Tamalean.Test.Attacker.UnionGapBefore
import Tamalean.Test.Attacker.XorGap
import Tamalean.Test.Checker.CheckVsCheckOpen
import Tamalean.Test.Checker.ClashCloser
import Tamalean.Test.Checker.ClosureRegression
import Tamalean.Test.Checker.KdChains
import Tamalean.Test.Checker.LeafReductions
import Tamalean.Test.Checker.MinimalPSKChecks
import Tamalean.Test.Checker.NodeReaders
import Tamalean.Test.Checker.Nodes
import Tamalean.Test.Checker.OccursCheck
import Tamalean.Test.Checker.OpenEquality
import Tamalean.Test.Checker.RefutationChecker
import Tamalean.Test.Checker.RegistryEvidence
import Tamalean.Test.Checker.SlotClasses
import Tamalean.Test.Checker.TimeGuard
import Tamalean.Test.DSL.Equalities
import Tamalean.Test.Frontend.Builtins
import Tamalean.Test.Frontend.DHModel
import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Test.Frontend.MinimalPSKSmoke
import Tamalean.Test.Frontend.Signature
import Tamalean.Test.Frontend.XorModel
import Tamalean.Test.FullAttacker.FullRegistry
import Tamalean.Test.FullAttacker.Bridge
import Tamalean.Test.FullAttacker.Multiset
import Tamalean.Test.FullAttacker.Xor
import Tamalean.Test.FullAttacker.DH
import Tamalean.Test.FullAttacker.Tactics
import Tamalean.Test.FullAttacker.Frontend
import Tamalean.Test.Redundancy.DeconstructionFirst
import Tamalean.Test.Redundancy.FreshNames
import Tamalean.Test.Redundancy.Merges
import Tamalean.Test.Redundancy.NoIEquality
import Tamalean.Test.Redundancy.NodeReaders
import Tamalean.Test.Redundancy.NonRedundantTraces
import Tamalean.Test.Redundancy.NormalConstruction
import Tamalean.Test.Redundancy.Pairing
import Tamalean.Test.Redundancy.UnionElements
import Tamalean.Test.Reuse.Checker
import Tamalean.Test.Reuse.CheckerDH
import Tamalean.Test.Reuse.Lemmas
import Tamalean.Test.Reuse.LemmasDH
import Tamalean.Test.Reuse.LemmasXor
import Tamalean.Test.Search.DeadEnds
import Tamalean.Test.Search.DeadEndsXor
import Tamalean.Test.Search.LeafMoves
import Tamalean.Test.Search.RefutationSearch
import Tamalean.Test.Search.SolvedCheck
import Tamalean.Test.Search.SolvedCheckHarness
import Tamalean.Test.Semantics.CollapseCounterexample
import Tamalean.Test.Semantics.ConstraintEval
import Tamalean.Test.Semantics.DHNormalization
import Tamalean.Test.Semantics.FrStep
import Tamalean.Test.Semantics.FreshLabel
import Tamalean.Test.Semantics.FreshLabelDH
import Tamalean.Test.Semantics.GuardedEqualities
import Tamalean.Test.Semantics.GuardedInvariance
import Tamalean.Test.Semantics.Lineage
import Tamalean.Test.Semantics.Patterns
import Tamalean.Test.Semantics.Providers
import Tamalean.Test.Semantics.RenamingInvariance
import Tamalean.Test.Semantics.WitnessChecks
import Tamalean.Test.Sources.Derivations
import Tamalean.Test.Sources.DerivationsXor
import Tamalean.Test.Sources.MinimalPSKDerived
import Tamalean.Test.Sources.MultisetSources
import Tamalean.Test.Sources.SourcesUnderCriteria
import Tamalean.Test.Spthy.DeepDestructors
import Tamalean.Test.Spthy.MinimalSpthy
import Tamalean.Test.Spthy.SpthyReader
import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Test.Tactics.GrindLeavesDH
import Tamalean.Test.Tactics.GrindLeavesMinimal
import Tamalean.Test.Tactics.InteractiveRefutation
import Tamalean.Test.Tactics.NativeCheck
import Tamalean.Test.Tactics.Priority.AesopFirst
import Tamalean.Test.Tactics.Priority.Check
import Tamalean.Test.Tactics.Priority.EngineFirst
import Tamalean.Test.Theories.AlienHeadSanity
import Tamalean.Test.Theories.DHGroundLayer
import Tamalean.Test.Theories.DHGroupFreshSubterm
import Tamalean.Test.Theories.DHGroupKeys
import Tamalean.Test.Theories.DHObstacles
import Tamalean.Test.Theories.DestructorConservative
import Tamalean.Test.Theories.NormalizationSpec
import Tamalean.Test.Theories.RTheoryFresh
import Tamalean.Test.Theories.XorTheory

/-!
# The test library

Everything that pins Tamalean's behaviour down and that nothing else builds on: regression
tests, demos and tripwires of the engine and the proof library, smoke tests of the generated
models, and the tests of the frontends, the checker, the search, the tactics and lemma reuse.
`lake test` builds it; `lake build` does not.  Its folders say what is tested.
-/
