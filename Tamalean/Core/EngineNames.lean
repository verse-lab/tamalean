module

public import Tamalean.Engine.Tactics.RefutationVisualize
public import Tamalean.Engine.Tactics.WitnessTactic
public import Tamalean.Engine.Tactics.SourceTables
public import Tamalean.Engine.Frontend.TamarinFile
public import Tamalean.Engine.Frontend.CertifyTheory
public import Tamalean.Engine.Frontend.DSL
public import Tamalean.Core.ModuloE.QuotientSemantics
public import Tamalean.Core.Normalized.Origination
public import Tamalean.Core.Normalized.ModuloTheorySound
public import Tamalean.Core.Normalized.RegistrySound
public import Tamalean.Core.Normalized.WitnessSound
public import Tamalean.Core.Normalized.ConstraintNormalSound
public import Tamalean.Core.NonRedundant.Redundancy
public import Tamalean.Core.NonRedundant.Restrictions
public import Tamalean.Core.Proof.Sources.TraceFacts
public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Core.Proof.Checker.RefutationCheckerSound
public import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
public import Tamalean.Core.Proof.Checker.LeafPlanCheckerSound
public import Tamalean.Core.Proof.Checker.LemmaReuseSound
public import Tamalean.Core.Proof.Checker.RedundancyBuiltin
public import Tamalean.Core.Proof.Checker.RedundancyCommutativeSound
public import Tamalean.Core.Proof.Checker.RedundancyDeductionCriteria
public import Tamalean.Core.Proof.Checker.RedundancyDeductionOrder
public import Tamalean.Core.Proof.Checker.RedundancyUnion
public import Tamalean.Core.Proof.Sources.SourceCasesSound
public import Tamalean.Core.Proof.Sources.RestrictedSources
public import Tamalean.Core.Search.SolvedFormSound
public import Tamalean.Core.Proof.Leaves.Lemmas
public import Tamalean.Core.Textbook.DestructorConstructions.Instance
public import Tamalean.Core.Textbook.Layers
public import Tamalean.Core.NonRedundant.RestrictedReuse
public import Tamalean.Core.SplitAttacker.Model
public import Tamalean.Core.SplitAttacker.Bridge
import all Tamalean.Engine.Frontend.CertifyTheory
import all Tamalean.Engine.Frontend.DSL
import all Tamalean.Engine.Frontend.TamarinFile
import all Tamalean.Engine.Frontend.TamarinFrontend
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
meta import Tamalean.Core.ModuloE.QuotientSemantics
meta import Tamalean.Core.Normalized.Origination
meta import Tamalean.Core.Normalized.ModuloTheorySound
meta import Tamalean.Core.Normalized.RegistrySound
meta import Tamalean.Core.Normalized.WitnessSound
meta import Tamalean.Core.NonRedundant.Redundancy
meta import Tamalean.Core.NonRedundant.Restrictions
meta import Tamalean.Core.NonRedundant.RestrictedReuse
meta import Tamalean.Core.Proof.Sources.TraceFacts
meta import Tamalean.Engine.Proof.Checker.RefutationChecker
meta import Tamalean.Core.Proof.Checker.RefutationCheckerSound
meta import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
meta import Tamalean.Core.Proof.Checker.LeafPlanCheckerSound
meta import Tamalean.Core.Proof.Checker.LemmaReuseSound
meta import Tamalean.Core.Proof.Checker.RedundancyBuiltin
meta import Tamalean.Core.Proof.Checker.RedundancyCommutativeSound
meta import Tamalean.Core.Proof.Checker.RedundancyDeductionCriteria
meta import Tamalean.Core.Proof.Checker.RedundancyDeductionOrder
meta import Tamalean.Core.Proof.Checker.RedundancyUnion
meta import Tamalean.Core.Proof.Sources.SourceCasesSound
meta import Tamalean.Core.Proof.Sources.RestrictedSources
meta import Tamalean.Core.Search.SolvedFormSound
meta import Tamalean.Core.Proof.Leaves.Lemmas
meta import Tamalean.Core.Textbook.DestructorConstructions.Instance
meta import Tamalean.Core.Textbook.Layers
import Tamalean.Core.Proof.Checker.RenameSound
import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Search.Invariant.SidesRecorded
import Tamalean.Core.Search.Invariant.EvalGuardSim
import Tamalean.Core.Search.Invariant.RenameSim
import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Search.Invariant.Decompositions
import Tamalean.Core.Search.Invariant.NormalConditions
import Tamalean.Core.Search.Invariant.NodesOfRegistry
import Tamalean.Core.Textbook.DestructorConstructions.Bridge
import Tamalean.Core.Textbook.DestructorConstructions.Simulation
import Tamalean.Core.Search.SeedSound
import Tamalean.Core.Search.ConjunctsSound
import Tamalean.Core.Search.InductionStepSound
import Tamalean.Core.NonRedundant.Prefixes
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Proof.Checker.KdChainsSound
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Proof.Checker.EdgesSound
import Tamalean.Core.Proof.Uniqueness.LinearCollisionSound
import Tamalean.Core.Proof.Checker.SolveForSound
import Tamalean.Core.Normalized.ConstraintEvalSound
import Tamalean.Core.Proof.Checker.NodeEqSound
import Tamalean.Core.Proof.Checker.NodeBindingSound
import Tamalean.Core.Proof.Constraints.AtomDistinctSound
import Tamalean.Core.Proof.Constraints.FreshTwiceSound
import Tamalean.Core.Proof.Constraints.TimeGuardSound
import Tamalean.Core.Proof.Invariants.KnowledgeAtom
import Tamalean.Core.Proof.Invariants.ExposureGraphSound
import Tamalean.Core.Proof.Checker.ExploitSound
import Tamalean.Core.Proof.Constraints.ClashCloserSound
import Tamalean.Core.Proof.Constraints.SlotClassesSound
import Tamalean.Core.Theory.FreshSubtermSound
import Tamalean.Core.Normalized.QuotientTransfer
import Tamalean.Core.Theory.DestructorConservativeSound
import Tamalean.Core.Normalized.StandardRegistrySound
import Tamalean.Core.Proof.Uniqueness.Lineage
import Tamalean.Core.Theory.DestructorAlienHead
import Tamalean.Core.Proof.Sources.Deduction
import Tamalean.Core.Proof.Constraints.AtomPartitionSound
import Tamalean.Core.Proof.Leaves.ACOp
import Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import Tamalean.Core.Proof.Matching.MatchDom
import Tamalean.Core.Proof.Matching.ValuationsBridge
import Tamalean.Core.Proof.Leaves.Theory
import Tamalean.Core.Theory.VariantsSound
import Tamalean.Core.Theory.SpineSubterm
import Tamalean.Core.Theory.ClashSound
import Tamalean.Core.Theory.DestructorMatchSound
import Tamalean.Core.Proof.Matching.Determinacy
import Tamalean.Core.Theory.TermOrderSound
import Tamalean.Core.Proof.Leaves.Attr
meta import Tamalean.Core.Proof.Checker.RenameSound
meta import Tamalean.Core.Search.Invariant.GuardedUniversals
meta import Tamalean.Core.Search.Invariant.SidesRecorded
meta import Tamalean.Core.Search.Invariant.EvalGuardSim
meta import Tamalean.Core.Search.Invariant.RenameSim
meta import Tamalean.Core.Search.ReachedSound
meta import Tamalean.Core.Search.Invariant.Decompositions
meta import Tamalean.Core.Search.Invariant.NormalConditions
meta import Tamalean.Core.Search.Invariant.NodesOfRegistry
meta import Tamalean.Core.Textbook.DestructorConstructions.Bridge
meta import Tamalean.Core.Textbook.DestructorConstructions.Simulation
meta import Tamalean.Core.Search.SeedSound
meta import Tamalean.Core.Search.ConjunctsSound
meta import Tamalean.Core.Proof.Checker.DefVariantsSound
meta import Tamalean.Core.Proof.Checker.KdChainsSound
meta import Tamalean.Core.Proof.Checker.SubstituteSound
meta import Tamalean.Core.Proof.Constraints.IrreducibleSound
meta import Tamalean.Core.Proof.Checker.EdgesSound
meta import Tamalean.Core.Proof.Uniqueness.LinearCollisionSound
meta import Tamalean.Core.Proof.Checker.SolveForSound
meta import Tamalean.Core.Normalized.ConstraintEvalSound
meta import Tamalean.Core.Proof.Checker.NodeEqSound
meta import Tamalean.Core.Proof.Checker.NodeBindingSound
meta import Tamalean.Core.Proof.Constraints.AtomDistinctSound
meta import Tamalean.Core.Proof.Constraints.FreshTwiceSound
meta import Tamalean.Core.Proof.Constraints.TimeGuardSound
meta import Tamalean.Core.Proof.Invariants.KnowledgeAtom
meta import Tamalean.Core.Proof.Invariants.ExposureGraphSound
meta import Tamalean.Core.Proof.Checker.ExploitSound
meta import Tamalean.Core.Proof.Constraints.ClashCloserSound
meta import Tamalean.Core.Proof.Constraints.SlotClassesSound
meta import Tamalean.Core.Theory.FreshSubtermSound
meta import Tamalean.Core.Normalized.QuotientTransfer
meta import Tamalean.Core.Theory.DestructorConservativeSound
meta import Tamalean.Core.Normalized.StandardRegistrySound
meta import Tamalean.Core.Proof.Uniqueness.Lineage
meta import Tamalean.Core.Theory.DestructorAlienHead
meta import Tamalean.Core.Proof.Sources.Deduction
meta import Tamalean.Core.Proof.Constraints.AtomPartitionSound
meta import Tamalean.Core.Proof.Leaves.ACOp
meta import Tamalean.Core.Proof.Sources.ConsumeBridgeSound
meta import Tamalean.Core.Proof.Matching.MatchDom
meta import Tamalean.Core.Proof.Matching.ValuationsBridge
meta import Tamalean.Core.Proof.Leaves.Theory
meta import Tamalean.Core.Theory.VariantsSound
meta import Tamalean.Core.Theory.SpineSubterm
meta import Tamalean.Core.Theory.ClashSound
meta import Tamalean.Core.Theory.DestructorMatchSound
meta import Tamalean.Core.Proof.Matching.Determinacy
meta import Tamalean.Core.Theory.TermOrderSound
meta import Tamalean.Core.Proof.Leaves.Attr

/-!
# The proof library's constants that the tactics name

The tactics, the visualizer and the frontend build proofs and statements with constants of the
proof library, which their code does not import: the soundness theorems of the checkers, the
semantics the statements are written in, the certificates of sources and lemmas.  They name these
constants by unchecked name literals
(`` `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound ``, and `mkCIdent` in a syntax
quotation), which are resolved in the user's file, where both libraries are loaded.  A literal
is not checked when its module is compiled, so this module checks them when the library is
built:

* every constant in `named` exists, with the kind the code expects (a theorem it applies, a
  definition it unfolds or builds, a class it synthesizes);
* every name literal under `Tamalean.Core` or `Tamalean.Spec` in the code of the tactics, the
  visualizer, the frontend and the search names a constant (or a namespace, which a syntax
  quotation records for its identifiers);
* the `grind` attribute the leaf tactics call `grind` with (`tamalean_leaf`) is registered.

So a typo in a literal fails the build, as an unknown constant in a double-backtick name does.
-/

public section

open Tamalean.Spec

namespace Tamalean.Core.EngineNames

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
    (`Tamalean.Spec.DYModel.toModel, .definition),
    (`Tamalean.Core.SplitAttacker.TakesUnionsApart, .definition),
    (`Tamalean.Core.SplitAttacker.holds_iff, .theorem),
    (`Tamalean.Core.SplitAttacker.sat_iff, .theorem),
    (`Tamalean.Core.SplitAttacker.holds_iff_of_nil, .theorem),
    (`Tamalean.Core.SplitAttacker.sat_iff_of_nil, .theorem),
    (`Tamalean.Core.Builtin.criteria, .definition),
    (`Tamalean.Core.Builtin.deductionCriteria, .definition),
    (`Tamalean.Core.Builtin.deductionOrderCriteria, .definition),
    (`Tamalean.Core.Builtin.nonRedundant_of_nonRedundantB, .theorem),
    (`Tamalean.Core.Builtin.unionCriteria, .definition),
    (`Tamalean.Core.CommutativeDeconstruction.Requirements, .inductive),
    (`Tamalean.Core.CertifiedLemma, .inductive),
    (`Tamalean.Core.CertifiedLemma.holds, .theorem),
    (`Tamalean.Core.FormulaAtom.eval, .definition),
    (`Tamalean.Core.FormulaAtom.evalT, .definition),
    (`Tamalean.Core.GDetailedTrace.FreshUnique, .definition),
    (`Tamalean.Core.GDetailedTrace.actionAtIdx, .definition),
    (`Tamalean.Core.GRuleRegistry.DetailedTraces, .definition),
    (`Tamalean.Core.GRuleRegistry.RestrictionsHold, .definition),
    (`Tamalean.Core.GRuleRegistry.ValidTrace, .definition),
    (`Tamalean.Core.GRuleRegistry.actionAtIdx, .definition),
    (`Tamalean.Core.GRuleRegistry.actionAtIdx_eq, .theorem),
    (`Tamalean.Core.GRuleRegistry.frFromFresh_of_B, .theorem),
    (`Tamalean.Core.GRuleRegistry.textbook, .definition),
    (`Tamalean.Core.GStep, .inductive),
    (`Tamalean.Core.GStep.lawfulRule, .definition),
    (`Tamalean.Core.GStep.valuation, .definition),
    (`Tamalean.Spec.GTermCondition.evalT, .definition),
    (`Tamalean.Core.GTheory.TermEq, .definition),
    (`Tamalean.Core.HasRedundancyCriteria, .inductive),
    (`Tamalean.Core.HasRedundancyCriteria.criteria, .definition),
    (`Tamalean.Core.ModuloTheory.Holds, .definition),
    (`Tamalean.Core.ModuloTheory.HoldsNonRedundant, .definition),
    (`Tamalean.Core.ModuloTheory.HoldsUnder, .definition),
    (`Tamalean.Core.ModuloTheory.Sat, .definition),
    (`Tamalean.Core.ModuloTheory.SatNonRedundant, .definition),
    (`Tamalean.Core.ModuloTheory.SatUnder, .definition),
    (`Tamalean.Core.ModuloTheory.holds_iff, .theorem),
    (`Tamalean.Core.ModuloTheory.holds_iff_holdsNonRedundant, .theorem),
    (`Tamalean.Core.ModuloTheory.holdsUnder_iff, .theorem),
    (`Tamalean.Core.ModuloTheory.not_holds_of_witness, .theorem),
    (`Tamalean.Core.ModuloTheory.sat_of_witness, .theorem),
    (`Tamalean.Core.ModuloTheory.satUnder_iff, .theorem),
    (`Tamalean.Core.NNFFormula.eval, .definition),
    (`Tamalean.Core.NNFFormula.evalT, .definition),
    (`Tamalean.Core.RedundancyCriteria.NonRedundant, .definition),
    (`Tamalean.Core.RedundancyCriteria.NonRedundantUnder, .definition),
    (`Tamalean.Core.RedundancyCriteria.NonRedundantUnder.nonRedundant, .theorem),
    (`Tamalean.Core.RedundancyCriteria.NonRedundantUnder.of, .theorem),
    (`Tamalean.Core.RedundancyCriteria.PrefixClosed, .inductive),
    (`Tamalean.Core.RedundancyCriteria.checkerData, .definition),
    (`Tamalean.Core.RedundancyCriteria.eliminate, .definition),
    (`Tamalean.Core.RedundancyCriteria.holds_iff, .theorem),
    (`Tamalean.Core.RedundancyCriteria.none, .definition),
    (`Tamalean.Core.Refutation.Checker.Constraint.holds, .definition),
    (`Tamalean.Core.Refutation.Checker.CtxRealized, .definition),
    (`Tamalean.Core.Refutation.Checker.CtxRealized.of_trace, .theorem),
    (`Tamalean.Core.Refutation.Checker.CtxRealized.toNormal, .theorem),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidence, .inductive),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidence.extend, .definition),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidence.extend_sound, .theorem),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidence.kdBeforeKu, .definition),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidence.kdUnique, .definition),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidence.kuUnique, .definition),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidenceSound, .inductive),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidenceSound.kdBeforeKu_sound, .theorem),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidenceSound.kdUnique_sound, .theorem),
    (`Tamalean.Core.Refutation.Checker.ReductionEvidenceSound.kuUnique_sound, .theorem),
    (`Tamalean.Core.Refutation.Checker.canonTEqAll_evalT, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlan_sound, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlanPiece_sound, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlanPiece_sound_all, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlanPiece_sound_all_graph, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlanPiece_sound_graph, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlanPiece_sound_graphOn, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_graphOn, .theorem),
    (`Tamalean.Core.Refutation.Checker.DefaultGraphSourcesUnderRestrictions, .inductive),
    (`Tamalean.Core.Refutation.Checker.SourceEntry.graphSourcesExtendOnUnder, .theorem),
    (`Tamalean.Core.Refutation.Checker.SourceEntry.graphSourcesWithExtendOnUnder, .theorem),
    (`Tamalean.Core.Refutation.Checker.GraphSource.extendsOn_under, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkReductionR_step, .theorem),
    (`Tamalean.Core.Refutation.Checker.checkReductionG_step, .theorem),
    (`Tamalean.Core.Refutation.Leaf.ConcAt, .definition),
    (`Tamalean.Core.Refutation.Leaf.InState, .definition),
    (`Tamalean.Core.Refutation.Leaf.LeafTheory, .inductive),
    (`Tamalean.Core.Refutation.Leaf.LeafTheory.attrs, .definition),
    (`Tamalean.Core.Refutation.Leaf.LeafTheory.fact, .definition),
    (`Tamalean.Core.Refutation.Leaf.LeafTheory.proof, .theorem),
    (`Tamalean.Core.Refutation.Leaf.LinPremAt, .definition),
    (`Tamalean.Core.Refutation.Leaf.PremAt, .definition),
    (`Tamalean.Core.Refutation.Leaf.RealImp, .definition),
    (`Tamalean.Core.Refutation.Leaf.RuleAt, .definition),
    (`Tamalean.Core.Refutation.Leaf.adjacent_le, .theorem),
    (`Tamalean.Core.Refutation.Leaf.ctxRealized_elim, .theorem),
    (`Tamalean.Core.Refutation.Leaf.ctxRealized_sublist, .theorem),
    (`Tamalean.Core.Refutation.Induction.holdsNonRedundantUnder_of_implies, .theorem),
    (`Tamalean.Core.Refutation.Induction.holdsNonRedundant_of_implies, .theorem),
    (`Tamalean.Core.Refutation.Induction.holdsUnder_of_implies, .theorem),
    (`Tamalean.Core.Refutation.Induction.holds_of_implies, .theorem),
    (`Tamalean.Core.Refutation.Induction.implies_conjuncts, .theorem),
    (`Tamalean.Core.Refutation.Induction.holdsNonRedundant_of_stepCases, .theorem),
    (`Tamalean.Core.Refutation.Induction.holdsNonRedundant_of_stepCasesUnder, .theorem),
    (`Tamalean.Core.Refutation.Induction.holds_of_stepCases, .theorem),
    (`Tamalean.Core.Refutation.Induction.moduloHoldsUnder_of_implies, .theorem),
    (`Tamalean.Core.Refutation.Induction.moduloHolds_of_implies, .theorem),
    (`Tamalean.Core.Refutation.Seed.holdsNonRedundant_of_seedOf, .theorem),
    (`Tamalean.Core.Refutation.Seed.holdsNonRedundant_restricted_of_seedOf, .theorem),
    (`Tamalean.Core.Refutation.Seed.holds_of_seedOf, .theorem),
    (`Tamalean.Core.ReusableLemma.Holds, .definition),
    (`Tamalean.Core.ReusableLemma.ofHolds, .definition),
    (`Tamalean.Core.ReusableLemma.ofTextbook, .definition),
    (`Tamalean.Core.ReusableLemma.ofTextbook_holds, .theorem),
    (`Tamalean.Core.ReusableLemma.ofTextbookUnder, .definition),
    (`Tamalean.Core.ReusableLemma.ofTextbookUnder_holdsOnUnder, .theorem),
    (`Tamalean.Core.ReusableLemma.ofHoldsUnder, .definition),
    (`Tamalean.Core.ReusableLemma.ofHoldsUnder_holdsOnUnder, .theorem),
    (`Tamalean.Core.ReusableLemma.ofHoldsUnderNormalized, .definition),
    (`Tamalean.Core.ReusableLemma.ofHoldsUnderNormalized_holdsOnUnder, .theorem),
    (`Tamalean.Core.ReusableLemma.ofHoldsNonRedundantUnder, .definition),
    (`Tamalean.Core.ReusableLemma.ofHoldsNonRedundantUnder_holdsOnUnder, .theorem),
    (`Tamalean.Core.ReusableLemma.HoldsOn.under, .theorem),
    (`Tamalean.Core.ReusableLemma.ofHolds_holds, .theorem),
    (`Tamalean.Core.ReusableLemma.ofModuloHolds, .definition),
    (`Tamalean.Core.ReusableLemma.ofModuloHolds_holds, .theorem),
    (`Tamalean.Core.ReusableLemma.seed, .theorem),
    (`Tamalean.Core.ReusableLemma.seedOn, .theorem),
    (`Tamalean.Core.ReusableLemma.HoldsOn, .definition),
    (`Tamalean.Core.ReusableLemma.Holds.holdsOn, .theorem),
    (`Tamalean.Core.ReusableLemma.ofHoldsNonRedundant, .definition),
    (`Tamalean.Core.ReusableLemma.ofHoldsNonRedundant_holdsOn, .theorem),
    (`Tamalean.Core.CertifiedLemmaOn, .inductive),
    (`Tamalean.Core.CertifiedLemmaOn.holdsOn, .theorem),
    (`Tamalean.Core.TextbookAttacker.holdsNormalized_iff, .theorem),
    (`Tamalean.Core.TextbookAttacker.holds_iff, .theorem),
    (`Tamalean.Core.TextbookAttacker.not_holdsNormalized_of_not_holds, .theorem),
    (`Tamalean.Core.TextbookAttacker.not_holds_of_not_moduloHolds, .theorem),
    (`Tamalean.Core.TextbookAttacker.satNormalized_of_sat, .theorem),
    (`Tamalean.Core.TextbookAttacker.sat_of_moduloSat, .theorem),
    (`Tamalean.Core.TextbookDiagnostic, .inductive),
    (`Tamalean.Core.TextbookDiagnostic.why, .definition),
    (`Tamalean.Core.TextbookRequirements, .inductive),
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
    (`Tamalean.Core.Witness.not_holdsNonRedundant_of_check, .theorem),
    (`Tamalean.Core.Witness.not_holdsNonRedundant_of_check_of_bridgeable, .theorem),
    (`Tamalean.Core.Witness.not_holds_of_check, .theorem),
    (`Tamalean.Core.Witness.satNonRedundant_of_check, .theorem),
    (`Tamalean.Core.Witness.satNonRedundant_of_check_of_bridgeable, .theorem),
    (`Tamalean.Core.Witness.sat_of_check, .theorem),
    (`Tamalean.Core.Witness.traceOfD, .definition)]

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
      unless ((`Tamalean.Core).isPrefixOf q || (`Tamalean.Spec).isPrefixOf q) &&
          !q.hasMacroScopes do continue
      -- a quotation also records the namespaces its identifiers could denote
      unless env.contains q || env.isNamespace q do
        throwError "`{c}` names `{q}`, which does not exist"

end Tamalean.Core.EngineNames
