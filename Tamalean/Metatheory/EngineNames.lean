module

public import Tamalean.Engine.Tactics.RefutationVisualize
public import Tamalean.Engine.Tactics.WitnessTactic
public import Tamalean.Engine.Tactics.SourceTables
public import Tamalean.Engine.Frontend.TamarinFile
public import Tamalean.Engine.Frontend.CertifyTheory
public import Tamalean.Engine.Frontend.DSL
public import Tamalean.Metatheory.ModuloE.QuotientSemantics
public import Tamalean.Metatheory.Normalized.Origination
public import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Normalized.RegistrySound
public import Tamalean.Metatheory.Normalized.WitnessSound
public import Tamalean.Metatheory.Normalized.ConstraintNormalSound
public import Tamalean.Metatheory.NonRedundant.Redundancy
public import Tamalean.Metatheory.NonRedundant.Restrictions
public import Tamalean.Metatheory.Proof.Sources.TraceFacts
public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
public import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
public import Tamalean.Metatheory.Proof.Checker.FramedSound
public import Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
public import Tamalean.Metatheory.Proof.Checker.RedundancyCommutativeSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionCriteria
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder
public import Tamalean.Metatheory.Proof.Checker.RedundancyUnion
public import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
public import Tamalean.Metatheory.Proof.Sources.RestrictedSources
public import Tamalean.Metatheory.Proof.Sources.CaseDataSound
public import Tamalean.Metatheory.Search.SolvedFormSound
public import Tamalean.Metatheory.Proof.Leaves.Lemmas
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Instance
public import Tamalean.Metatheory.Textbook.Layers
public import Tamalean.Metatheory.NonRedundant.RestrictedReuse
public import Tamalean.Metatheory.SplitAttacker.Model
public import Tamalean.Metatheory.SplitAttacker.Bridge
import all Tamalean.Engine.Frontend.CertifyTheory
import all Tamalean.Engine.Frontend.DSL
import all Tamalean.Engine.Frontend.TamarinFile
import all Tamalean.Engine.Frontend.TamarinFrontend
import all Tamalean.Engine.Tactics.KernelForm
import all Tamalean.Engine.Tactics.KernelFormUsing
import all Tamalean.Engine.Tactics.KernelFormMore
import all Tamalean.Engine.Tactics.KernelRegistry
public import Tamalean.Engine.Tactics.FramedCheck
import all Tamalean.Engine.Tactics.FramedCheck
import all Tamalean.Engine.Search.SliceSettle
import all Tamalean.Engine.Tactics.LeafAutomation
import all Tamalean.Engine.Tactics.ModelBridge
import all Tamalean.Engine.Tactics.RefutationInteractive
import all Tamalean.Engine.Tactics.RefutationTactic
import all Tamalean.Engine.Tactics.RefutationVisualize
import all Tamalean.Engine.Tactics.RegistryRecord
import all Tamalean.Engine.Tactics.SourceTables
import all Tamalean.Engine.Tactics.Timing
import all Tamalean.Engine.Tactics.WitnessTactic
meta import Tamalean.Engine.Tactics.RefutationVisualize
meta import Tamalean.Engine.Tactics.WitnessTactic
meta import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Engine.Frontend.TamarinFile
meta import Tamalean.Engine.Frontend.CertifyTheory
meta import Tamalean.Engine.Frontend.DSL
meta import Tamalean.Metatheory.ModuloE.QuotientSemantics
meta import Tamalean.Metatheory.Normalized.Origination
meta import Tamalean.Metatheory.Normalized.ModuloTheorySound
meta import Tamalean.Metatheory.Normalized.RegistrySound
meta import Tamalean.Metatheory.Normalized.WitnessSound
meta import Tamalean.Metatheory.NonRedundant.Redundancy
meta import Tamalean.Metatheory.NonRedundant.Restrictions
meta import Tamalean.Metatheory.NonRedundant.RestrictedReuse
meta import Tamalean.Metatheory.Proof.Sources.TraceFacts
meta import Tamalean.Engine.Proof.Checker.RefutationChecker
meta import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
meta import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
meta import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
meta import Tamalean.Metatheory.Proof.Checker.FramedSound
meta import Tamalean.Metatheory.Proof.Checker.LemmaReuseSound
meta import Tamalean.Metatheory.Proof.Checker.RedundancyBuiltin
meta import Tamalean.Metatheory.Proof.Checker.RedundancyCommutativeSound
meta import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionCriteria
meta import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionOrder
meta import Tamalean.Metatheory.Proof.Checker.RedundancyUnion
meta import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
meta import Tamalean.Metatheory.Proof.Sources.RestrictedSources
meta import Tamalean.Metatheory.Search.SolvedFormSound
meta import Tamalean.Metatheory.Proof.Leaves.Lemmas
meta import Tamalean.Metatheory.Textbook.DestructorConstructions.Instance
meta import Tamalean.Metatheory.Textbook.Layers
import Tamalean.Metatheory.Proof.Checker.RenameSound
import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
import Tamalean.Metatheory.Search.Invariant.SidesRecorded
import Tamalean.Metatheory.Search.Invariant.EvalGuardSim
import Tamalean.Metatheory.Search.Invariant.RenameSim
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.Invariant.Decompositions
import Tamalean.Metatheory.Search.Invariant.NormalConditions
import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
import Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge
import Tamalean.Metatheory.Textbook.DestructorConstructions.Simulation
import Tamalean.Metatheory.Search.SeedSound
import Tamalean.Metatheory.Search.ConjunctsSound
import Tamalean.Metatheory.Search.InductionStepSound
import Tamalean.Metatheory.NonRedundant.Prefixes
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Proof.Checker.KdChainsSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Proof.Checker.EdgesSound
import Tamalean.Metatheory.Proof.Uniqueness.LinearCollisionSound
import Tamalean.Metatheory.Proof.Checker.SolveForSound
import Tamalean.Metatheory.Normalized.ConstraintEvalSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
import Tamalean.Metatheory.Proof.Checker.NodeBindingSound
import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
import Tamalean.Metatheory.Proof.Constraints.FreshTwiceSound
import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
import Tamalean.Metatheory.Proof.Invariants.ExposureGraphSound
import Tamalean.Metatheory.Proof.Checker.ExploitSound
import Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
import Tamalean.Metatheory.Theory.FreshSubtermSound
import Tamalean.Metatheory.Normalized.QuotientTransfer
import Tamalean.Metatheory.Theory.DestructorConservativeSound
import Tamalean.Metatheory.Normalized.StandardRegistrySound
import Tamalean.Metatheory.Proof.Uniqueness.Lineage
import Tamalean.Metatheory.Theory.DestructorAlienHead
import Tamalean.Metatheory.Proof.Sources.Deduction
import Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound
import Tamalean.Metatheory.Proof.Leaves.ACOp
import Tamalean.Metatheory.Proof.Sources.ConsumeBridgeSound
import Tamalean.Metatheory.Proof.Matching.MatchDom
import Tamalean.Metatheory.Proof.Matching.ValuationsBridge
import Tamalean.Metatheory.Proof.Leaves.Theory
import Tamalean.Metatheory.Theory.VariantsSound
import Tamalean.Metatheory.Theory.SpineSubterm
import Tamalean.Metatheory.Theory.ClashSound
import Tamalean.Metatheory.Theory.DestructorMatchSound
import Tamalean.Metatheory.Proof.Matching.Determinacy
import Tamalean.Metatheory.Theory.TermOrderSound
import Tamalean.Metatheory.Proof.Leaves.Attr
meta import Tamalean.Metatheory.Proof.Checker.RenameSound
meta import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
meta import Tamalean.Metatheory.Search.Invariant.SidesRecorded
meta import Tamalean.Metatheory.Search.Invariant.EvalGuardSim
meta import Tamalean.Metatheory.Search.Invariant.RenameSim
meta import Tamalean.Metatheory.Search.ReachedSound
meta import Tamalean.Metatheory.Search.Invariant.Decompositions
meta import Tamalean.Metatheory.Search.Invariant.NormalConditions
meta import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
meta import Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge
meta import Tamalean.Metatheory.Textbook.DestructorConstructions.Simulation
meta import Tamalean.Metatheory.Search.SeedSound
meta import Tamalean.Metatheory.Search.ConjunctsSound
meta import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
meta import Tamalean.Metatheory.Proof.Checker.KdChainsSound
meta import Tamalean.Metatheory.Proof.Checker.SubstituteSound
meta import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
meta import Tamalean.Metatheory.Proof.Checker.EdgesSound
meta import Tamalean.Metatheory.Proof.Uniqueness.LinearCollisionSound
meta import Tamalean.Metatheory.Proof.Checker.SolveForSound
meta import Tamalean.Metatheory.Normalized.ConstraintEvalSound
meta import Tamalean.Metatheory.Proof.Checker.NodeEqSound
meta import Tamalean.Metatheory.Proof.Checker.NodeBindingSound
meta import Tamalean.Metatheory.Proof.Constraints.AtomDistinctSound
meta import Tamalean.Metatheory.Proof.Constraints.FreshTwiceSound
meta import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
meta import Tamalean.Metatheory.Proof.Invariants.KnowledgeAtom
meta import Tamalean.Metatheory.Proof.Invariants.ExposureGraphSound
meta import Tamalean.Metatheory.Proof.Checker.ExploitSound
meta import Tamalean.Metatheory.Proof.Constraints.ClashCloserSound
meta import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound
meta import Tamalean.Metatheory.Theory.FreshSubtermSound
meta import Tamalean.Metatheory.Normalized.QuotientTransfer
meta import Tamalean.Metatheory.Theory.DestructorConservativeSound
meta import Tamalean.Metatheory.Normalized.StandardRegistrySound
meta import Tamalean.Metatheory.Proof.Uniqueness.Lineage
meta import Tamalean.Metatheory.Theory.DestructorAlienHead
meta import Tamalean.Metatheory.Proof.Sources.Deduction
meta import Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound
meta import Tamalean.Metatheory.Proof.Leaves.ACOp
meta import Tamalean.Metatheory.Proof.Sources.ConsumeBridgeSound
meta import Tamalean.Metatheory.Proof.Matching.MatchDom
meta import Tamalean.Metatheory.Proof.Matching.ValuationsBridge
meta import Tamalean.Metatheory.Proof.Leaves.Theory
meta import Tamalean.Metatheory.Theory.VariantsSound
meta import Tamalean.Metatheory.Theory.SpineSubterm
meta import Tamalean.Metatheory.Theory.ClashSound
meta import Tamalean.Metatheory.Theory.DestructorMatchSound
meta import Tamalean.Metatheory.Proof.Matching.Determinacy
meta import Tamalean.Metatheory.Theory.TermOrderSound
meta import Tamalean.Metatheory.Proof.Leaves.Attr

/-!
# The proof library's constants that the tactics name

The tactics, the visualizer and the frontend build proofs and statements with constants of the
proof library, which their code does not import: the soundness theorems of the checkers, the
semantics the statements are written in, the certificates of sources and lemmas.  They name these
constants by unchecked name literals
(`` `Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound ``, and `mkCIdent` in a syntax
quotation), which are resolved in the user's file, where both libraries are loaded.  A literal
is not checked when its module is compiled, so this module checks them when the library is
built:

* every constant in `named` exists, with the kind the code expects (a theorem it applies, a
  definition it unfolds or builds, a class it synthesizes);
* every name literal under `Tamalean.Engine`, `Tamalean.Metatheory` or `Tamalean.Spec` in the code of the tactics, the
  visualizer, the frontend and the search names a constant (or a namespace, which a syntax
  quotation records for its identifiers);
* the `grind` attribute the leaf tactics call `grind` with (`tamalean_leaf`) is registered.

So a typo in a literal fails the build, as an unknown constant in a double-backtick name does.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.EngineNames
open Tamalean.Engine

open Lean

/-- The kind of constant a literal names. -/
inductive Kind where
  | theorem | definition | inductive
  deriving BEq, Repr

/-- The kind of a constant. -/
def kindOf : ConstantInfo → Option Kind
  | .thmInfo _ => some .theorem
  | .defnInfo _ => some .definition
  | .inductInfo _ => some .inductive
  | _ => none

/-- The proof library's constants the tactics and the frontend name, with their kinds. -/
def named : List (Name × Kind) := [
    (`Tamalean.Spec.Model.Holds, .definition),
    (`Tamalean.Spec.Model.Sat, .definition),
    (`Tamalean.Spec.LawfulModel.toModel, .definition),
    (`Tamalean.Spec.DYModel.toLawfulModel, .definition),
    (`Tamalean.Metatheory.SplitAttacker.TakesUnionsApart, .definition),
    (`Tamalean.Metatheory.SplitAttacker.holds_iff, .theorem),
    (`Tamalean.Metatheory.SplitAttacker.sat_iff, .theorem),
    (`Tamalean.Metatheory.SplitAttacker.holds_iff_of_nil, .theorem),
    (`Tamalean.Metatheory.SplitAttacker.sat_iff_of_nil, .theorem),
    (`Tamalean.Metatheory.Builtin.criteria, .definition),
    (`Tamalean.Metatheory.Builtin.deductionCriteria, .definition),
    (`Tamalean.Metatheory.Builtin.deductionOrderCriteria, .definition),
    (`Tamalean.Metatheory.Builtin.nonRedundant_of_nonRedundantB, .theorem),
    (`Tamalean.Metatheory.Builtin.unionCriteria, .definition),
    (`Tamalean.Metatheory.CommutativeDeconstruction.Requirements, .inductive),
    (`Tamalean.Metatheory.CertifiedLemma, .inductive),
    (`Tamalean.Metatheory.CertifiedLemma.holds, .theorem),
    (`Tamalean.Engine.FormulaAtom.eval, .definition),
    (`Tamalean.Engine.FormulaAtom.evalT, .definition),
    (`Tamalean.Metatheory.GDetailedTrace.FreshUnique, .definition),
    (`Tamalean.Metatheory.GDetailedTrace.actionAtIdx, .definition),
    (`Tamalean.Engine.GRuleRegistry.DetailedTraces, .definition),
    (`Tamalean.Engine.GRuleRegistry.RestrictionsHold, .definition),
    (`Tamalean.Engine.GRuleRegistry.ValidTrace, .definition),
    (`Tamalean.Engine.GRuleRegistry.actionAtIdx, .definition),
    (`Tamalean.Engine.GRuleRegistry.actionAtIdx_eq, .theorem),
    (`Tamalean.Engine.GRuleRegistry.frFromFresh_of_B, .theorem),
    (`Tamalean.Engine.GRuleRegistry.textbook, .definition),
    (`Tamalean.Metatheory.GStep, .inductive),
    (`Tamalean.Metatheory.GStep.lawfulRule, .definition),
    (`Tamalean.Metatheory.GStep.valuation, .definition),
    (`Tamalean.Spec.GTermCondition.evalT, .definition),
    (`Tamalean.Engine.GTheory.TermEq, .definition),
    (`Tamalean.Metatheory.HasRedundancyCriteria, .inductive),
    (`Tamalean.Metatheory.HasRedundancyCriteria.criteria, .definition),
    (`Tamalean.Engine.ModuloTheory.Holds, .definition),
    (`Tamalean.Engine.ModuloTheory.HoldsNonRedundant, .definition),
    (`Tamalean.Engine.ModuloTheory.HoldsUnder, .definition),
    (`Tamalean.Engine.ModuloTheory.Sat, .definition),
    (`Tamalean.Engine.ModuloTheory.SatNonRedundant, .definition),
    (`Tamalean.Engine.ModuloTheory.SatUnder, .definition),
    (`Tamalean.Engine.ModuloTheory.holds_iff, .theorem),
    (`Tamalean.Engine.ModuloTheory.holds_iff_holdsNonRedundant, .theorem),
    (`Tamalean.Engine.ModuloTheory.holdsUnder_iff, .theorem),
    (`Tamalean.Engine.ModuloTheory.not_holds_of_witness, .theorem),
    (`Tamalean.Engine.ModuloTheory.sat_of_witness, .theorem),
    (`Tamalean.Engine.ModuloTheory.satUnder_iff, .theorem),
    (`Tamalean.Engine.NNFFormula.eval, .definition),
    (`Tamalean.Engine.NNFFormula.evalT, .definition),
    (`Tamalean.Metatheory.RedundancyCriteria.NonRedundant, .definition),
    (`Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder, .definition),
    (`Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder.nonRedundant, .theorem),
    (`Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder.of, .theorem),
    (`Tamalean.Metatheory.RedundancyCriteria.PrefixClosed, .inductive),
    (`Tamalean.Metatheory.RedundancyCriteria.checkerData, .definition),
    (`Tamalean.Metatheory.RedundancyCriteria.eliminate, .definition),
    (`Tamalean.Metatheory.RedundancyCriteria.holds_iff, .theorem),
    (`Tamalean.Metatheory.RedundancyCriteria.none, .definition),
    (`Tamalean.Engine.Refutation.Checker.Constraint.holds, .definition),
    (`Tamalean.Metatheory.Refutation.Checker.CtxRealized, .definition),
    (`Tamalean.Metatheory.Refutation.Checker.CtxRealized.of_trace, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.CtxRealized.toNormal, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidence, .inductive),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidence.extend, .definition),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidence.extend_sound, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidence.kdBeforeKu, .definition),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidence.kdUnique, .definition),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidence.kuUnique, .definition),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound, .inductive),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound.kdBeforeKu_sound, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound.kdUnique_sound, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound.kuUnique_sound, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.canonTEqAll_evalT, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_all, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlanPiece_sound, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlanPiece_sound_all, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlanPiece_sound_all_graph, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlanPiece_sound_graph, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlanPiece_sound_graphOn, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkLeafPlan_sound_graphOn, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.DefaultGraphSourcesUnderRestrictions, .inductive),
    (`Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesExtendOnUnder, .theorem),
    (`Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesWithExtendOnUnder, .theorem),
    (`Tamalean.Engine.Refutation.Checker.GraphSource.extendsOn_under, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkReductionR_step, .theorem),
    (`Tamalean.Metatheory.Refutation.Checker.checkReductionG_step, .theorem),
    (`Tamalean.Metatheory.Refutation.Leaf.ConcAt, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.InState, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.LeafTheory, .inductive),
    (`Tamalean.Metatheory.Refutation.Leaf.LeafTheory.attrs, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.LeafTheory.fact, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.LeafTheory.proof, .theorem),
    (`Tamalean.Metatheory.Refutation.Leaf.LinPremAt, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.PremAt, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.RealImp, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.RuleAt, .definition),
    (`Tamalean.Metatheory.Refutation.Leaf.adjacent_le, .theorem),
    (`Tamalean.Metatheory.Refutation.Leaf.ctxRealized_elim, .theorem),
    (`Tamalean.Metatheory.Refutation.Leaf.ctxRealized_sublist, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holdsNonRedundantUnder_of_implies, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_implies, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holdsUnder_of_implies, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holds_of_implies, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.implies_conjuncts, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCases, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holdsNonRedundant_of_stepCasesUnder, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.holds_of_stepCases, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.moduloHoldsUnder_of_implies, .theorem),
    (`Tamalean.Metatheory.Refutation.Induction.moduloHolds_of_implies, .theorem),
    (`Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_of_seedOf, .theorem),
    (`Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_restricted_of_seedOf, .theorem),
    (`Tamalean.Metatheory.Refutation.Seed.holds_of_seedOf, .theorem),
    (`Tamalean.Engine.ReusableLemma.Holds, .definition),
    (`Tamalean.Engine.ReusableLemma.ofHolds, .definition),
    (`Tamalean.Engine.ReusableLemma.ofTextbook, .definition),
    (`Tamalean.Engine.ReusableLemma.ofTextbook_holds, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofTextbookUnder, .definition),
    (`Tamalean.Engine.ReusableLemma.ofTextbookUnder_holdsOnUnder, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofHoldsUnder, .definition),
    (`Tamalean.Engine.ReusableLemma.ofHoldsUnder_holdsOnUnder, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofHoldsUnderNormalized, .definition),
    (`Tamalean.Engine.ReusableLemma.ofHoldsUnderNormalized_holdsOnUnder, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofHoldsNonRedundantUnder, .definition),
    (`Tamalean.Engine.ReusableLemma.ofHoldsNonRedundantUnder_holdsOnUnder, .theorem),
    (`Tamalean.Engine.ReusableLemma.HoldsOn.under, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofHolds_holds, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofModuloHolds, .definition),
    (`Tamalean.Engine.ReusableLemma.ofModuloHolds_holds, .theorem),
    (`Tamalean.Engine.ReusableLemma.seed, .theorem),
    (`Tamalean.Engine.ReusableLemma.seedOn, .theorem),
    (`Tamalean.Engine.ReusableLemma.HoldsOn, .definition),
    (`Tamalean.Engine.ReusableLemma.Holds.holdsOn, .theorem),
    (`Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant, .definition),
    (`Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant_holdsOn, .theorem),
    (`Tamalean.Metatheory.CertifiedLemmaOn, .inductive),
    (`Tamalean.Metatheory.CertifiedLemmaOn.holdsOn, .theorem),
    (`Tamalean.Metatheory.TextbookAttacker.holdsNormalized_iff, .theorem),
    (`Tamalean.Metatheory.TextbookAttacker.holds_iff, .theorem),
    (`Tamalean.Metatheory.TextbookAttacker.not_holdsNormalized_of_not_holds, .theorem),
    (`Tamalean.Metatheory.TextbookAttacker.not_holds_of_not_moduloHolds, .theorem),
    (`Tamalean.Metatheory.TextbookAttacker.satNormalized_of_sat, .theorem),
    (`Tamalean.Metatheory.TextbookAttacker.sat_of_moduloSat, .theorem),
    (`Tamalean.Metatheory.TextbookDiagnostic, .inductive),
    (`Tamalean.Metatheory.TextbookDiagnostic.why, .definition),
    (`Tamalean.Metatheory.TextbookRequirements, .inductive),
    (`Tamalean.Spec.TraceFormula.Holds, .definition),
    (`Tamalean.Spec.TraceFormula.HoldsE, .definition),
    (`Tamalean.Spec.TraceFormula.HoldsNonRedundant, .definition),
    (`Tamalean.Spec.TraceFormula.HoldsNonRedundant.intro, .theorem),
    (`Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder, .definition),
    (`Tamalean.Spec.TraceFormula.HoldsUnder, .definition),
    (`Tamalean.Spec.TraceFormula.Sat, .definition),
    (`Tamalean.Spec.TraceFormula.SatE, .definition),
    (`Tamalean.Spec.TraceFormula.SatNonRedundant, .definition),
    (`Tamalean.Spec.TraceFormula.SatNonRedundantUnder, .definition),
    (`Tamalean.Spec.TraceFormula.SatUnder, .definition),
    (`Tamalean.Spec.TraceFormula.destructorNames, .definition),
    (`Tamalean.Spec.TraceFormula.evalT, .definition),
    (`Tamalean.Spec.TraceFormula.holdsNonRedundantUnder_iff, .theorem),
    (`Tamalean.Spec.TraceFormula.holdsUnder_iff, .theorem),
    (`Tamalean.Spec.TraceFormula.satNonRedundantUnder_iff, .theorem),
    (`Tamalean.Spec.TraceFormula.satUnder_iff, .theorem),
    (`Tamalean.Spec.TraceFormula.toNNF_evalT, .theorem),
    (`Tamalean.Metatheory.Witness.not_holdsNonRedundant_of_check, .theorem),
    (`Tamalean.Metatheory.Witness.not_holdsNonRedundant_of_check_of_bridgeable, .theorem),
    (`Tamalean.Metatheory.Witness.not_holds_of_check, .theorem),
    (`Tamalean.Metatheory.Witness.satNonRedundant_of_check, .theorem),
    (`Tamalean.Metatheory.Witness.satNonRedundant_of_check_of_bridgeable, .theorem),
    (`Tamalean.Metatheory.Witness.sat_of_check, .theorem),
    (`Tamalean.Metatheory.Witness.traceOfD, .definition)]

/-- The modules whose code names the proof library's constants by literal. -/
def isMetaModule (m : Name) : Bool :=
  [`Tamalean.Engine.Tactics, `Tamalean.Engine.Frontend, `Tamalean.Engine.Search].any (·.isPrefixOf m)

/-- The names a value quotes with literals: `Name.mkStr` and `Name.mkNum` chains, the
constructors, and `Name.mkStr1` … `Name.mkStr8`. -/
meta partial def quotedName? (e : Expr) : Option Name := do
  let some c := e.getAppFn.constName? | none
  let args := e.getAppArgs
  if c == ``Name.anonymous && args.isEmpty then return .anonymous
  if (c == ``Name.mkStr || c == ``Name.str) && args.size == 2 then
    let .lit (.strVal s) := args[1]! | none
    return .str (← quotedName? args[0]!) s
  if (c == ``Name.mkNum || c == ``Name.num) && args.size == 2 then
    let .lit (.natVal k) := args[1]! | none
    return .num (← quotedName? args[0]!) k
  if c == Name.str ``Name s!"mkStr{args.size}" && 1 ≤ args.size && args.size ≤ 8 then
    let n ← args.foldlM (init := Name.anonymous) fun n a => do
      let .lit (.strVal s) := a | none
      return .str n s
    return n
  none

/-- Every name literal in `e`. -/
meta def quotedNames (e : Expr) : Array Name :=
  go e #[]
where
  go (e : Expr) (acc : Array Name) : Array Name :=
    match quotedName? e with
    | some n => acc.push n
    | none => match e with
      | .app f a => go a (go f acc)
      | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
      | .letE _ t v b _ => go b (go v (go t acc))
      | .mdata _ b | .proj _ _ b => go b acc
      | _ => acc

run_meta do
  let env ← getEnv
  unless (← Lean.Meta.Grind.getExtension? `tamalean_leaf).isSome do
    throwError "the leaf tactics call `grind` with the attribute `tamalean_leaf`, which is not \
      registered"
  for (n, k) in named do
    match env.find? n with
    | none => throwError "the tactics name `{n}`, which does not exist"
    | some ci =>
      -- a module exports a theorem as an axiom: the kind it was declared with
      let kind := match getOriginalConstKind? env n with
        | some .thm => some .theorem
        | some .defn => some .definition
        | _ => kindOf ci
      unless kind == some k do
        throwError "the tactics name `{n}` as a {repr k}, which it is not"
  for (c, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless isMetaModule env.header.moduleNames[idx.toNat]! do continue
    -- a matcher on a name literal quotes its prefixes, and a hygienic name is no constant
    if (c.toString.splitOn ".match_").length > 1 || c.hasMacroScopes then continue
    let some v := ci.value? |
      -- a definition of the tactics or the frontend, whose bodies their modules do not
      -- expose, from a module this module does not `import all`: its literals would go
      -- unchecked
      if isMarkedMeta env c && getOriginalConstKind? env c == some .defn then
        throwError "the value of `{c}` is not visible here: `import all` its module"
      continue
    for q in quotedNames v do
      unless ([`Tamalean.Engine, `Tamalean.Metatheory, `Tamalean.Spec].any (·.isPrefixOf q)) &&
          !q.hasMacroScopes do continue
      -- a quotation also records the namespaces its identifiers could denote
      unless env.contains q || env.isNamespace q do
        throwError "`{c}` names `{q}`, which does not exist"

end Tamalean.Metatheory.EngineNames
