module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.Minimal.CertifiedProofs
public import Tamalean.Examples.DH
public import Tamalean.Examples.Xor
public import Tamalean.Test.Spthy.SpthyReader
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Test.Checker.Chains
public import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Examples.DH
meta import Tamalean.Examples.Xor
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Test.Spthy.SpthyReader
meta import Tamalean.Test.Semantics.RenamingInvariance
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Checker.Chains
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
import all Tamalean.Examples.DH
import all Tamalean.Examples.DH.Lemmas
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.DH.Modulo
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
import all Tamalean.Test.Checker.Chains
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Reuse.Lemmas
import all Tamalean.Test.Semantics.RenamingInvariance
import all Tamalean.Test.Spthy.DeepDestructors
import all Tamalean.Test.Spthy.MinimalSpthy
import all Tamalean.Test.Spthy.SpthyReader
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
# The frontend states a model's lemmas against the textbook attacker

`model.Holds` and the `.spthy` reader state a lemma against the textbook attacker, the
attacker of the message deduction rules of Tamarin's publications, which applies every function
symbol, destructors included (`ModuloTheory.Holds registry.textbook φ`, and `ModuloTheory.Sat`
over the same registry for an exists-trace lemma).  A lemma on `KU` or `KD` is the exception: the
reader states it on the layer a clause of the command names, and the tactics refuse it
(`Tamalean.Test.Frontend.Restating`).  The tactics search and check against the registry's
attacker, and take a lemma there through the bridge (`TextbookAttacker.holds_iff`), or refuse it.
`Tactics.lean` checks the tactics on statements written out, their refusals among them; this file
checks what the frontend states, and what follows for the lemmas of the examples:

* the statements of the reader, by `rfl`, and those of the case studies;
* a lemma stated as `model.Holds`, and one read from a `.spthy` file, proved by bare
  `certify`: the proof goes through the bridge to the registry's attacker, and then through the
  one to its non-redundant traces;
* lemmas on `KU` restated over `K`, the action of the attacker sending a message, which is how a
  lemma against the textbook attacker mentions the attacker: where `KU` is in the antecedent alone
  the restatement is a lemma, which `certify` proves; where the consequent says that the attacker
  knows a message it is another lemma, and false, by an attack: `certify` finds it for the four
  such lemmas of MinimalPSK and for `chain_origin.spthy`'s `got_origin`, and `witness` checks one
  written by hand for `dh.spthy`'s sources lemma `types`;
* a lemma proved against the textbook attacker, reused (`ReusableLemma.ofTextbook`);
* the case studies: every lemma of `dh.spthy` and of `LAK06.spthy` but the sources lemma `types`
  is stated against the textbook attacker;
* the axioms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.Frontend

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Engine.Refutation.Interactive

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

/-! ## The statements -/

section Statements

open Tamalean.Examples.Minimal.MinimalPSK

/-- The reader states the model's statement, for a lemma over every trace and for an exists-trace
lemma. -/
example : Tamalean.Test.Spthy.MinimalExample.Lemmas.nonce_secrecy =
    Tamalean.Test.Spthy.MinimalExample.model.Holds
      (formula_of% Tamalean.Test.Spthy.MinimalExample.Lemmas.nonce_secrecy) := rfl

example : Tamalean.Test.Spthy.MinimalExample.Lemmas.executable =
    Tamalean.Test.Spthy.MinimalExample.model.Sat
      (formula_of% Tamalean.Test.Spthy.MinimalExample.Lemmas.executable) := rfl

end Statements

/-! ## A lemma through the bridge, by `certify` -/

section Bridged

open Tamalean.Examples.Minimal.MinimalPSK

/-- **A lemma stated as `model.Holds`, by bare `certify`.** -/
theorem register_fresh_unique :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  certify

-- The proofs go through the bridge to the registry's attacker, with the requirements the frontend
-- declared, and then through the checker over non-redundant traces: this lemma's, the lemma the
-- reader read from `formulas.spthy`, and nonce secrecy of MinimalPSK.
open Lean Meta in
run_meta do
  for thm in [``register_fresh_unique, ``Tamalean.Test.Spthy.SpthyReader.precedence,
      ``Tamalean.Examples.Minimal.CertifiedProofs.nonce_secrecy] do
    let consts ← proofConstants thm
    for c in [``TextbookAttacker.holds_iff, ``checkLeafPlan_sound] do
      -- the plan checker's theorem, or its form with the graph sources the model's table is
      unless (withFramed c ++ withFramed (c.appendAfter "_graph")).any consts.contains do
        throwError "the proof of {thm} does not mention {c}"

end Bridged

/-! ## Lemmas on `KU`, restated over `K`

A lemma against the textbook attacker mentions the attacker through `K`, the action of the
attacker sending a message: the textbook attacker has no `KU`.  Where a lemma on `KU` has it in the
antecedent alone, the restatement over `K` is a lemma against the textbook attacker, which
`certify` proves through the bridges: the four such lemmas of the tests are restated here
(`Tamalean.Test.Reuse.Lemmas.secrecy_K` is `secrecy_KU` so restated).  The lemmas on `KU` stay
next to them, stated against the registry's attacker: they are what the tests of the search on a
`KU` guard run on.  Where a lemma's consequent says that the attacker knows a message, the
restatement says that he sends it, which is another lemma, and false. -/

section Restated

open Tamalean.Examples.Minimal.MinimalPSK

/-- **`secrecy_KU_ordered` restated over `K`**: an initiator's nonce is sent by the attacker only
after a reveal of the initiator's key.  The lemma on `KU` orders the reveal before the attacker's
first knowledge of the nonce (`Tamalean.Test.Reuse.Lemmas.secrecy_KU_ordered`, against the
registry's attacker); this one orders it before his sending it, which is what a lemma against the
textbook attacker can say, and what follows from the other. -/
theorem secrecy_K_ordered :
    model.Holds (tamarinFormula
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & K(n) @ #j
        ==> Ex #r. Reveal(I) @ #r & #r < #j) := by
  certify

/-- **`secrecy_KU_ordered_honest` restated over `K`**: the same over any honest agent of the
session (`Tamalean.Test.Reuse.Lemmas.secrecy_KU_ordered_honest` is the lemma on `KU`). -/
theorem secrecy_K_ordered_honest :
    model.Holds (tamarinFormula
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & K(n) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i & #r < #j) := by
  certify

/-- **`secrecy_KU_eq` restated over `K`**: the secret and the message the attacker sends, joined
by an equality (`Tamalean.Test.DSL.Equalities.secrecy_KU_eq` is the lemma on `KU`). -/
theorem secrecy_K_eq :
    model.Holds (tamarinFormula
      All A B s t #i #j. Secret(A, B, s) @ #i & K(t) @ #j & s = t
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify

/-- Reused as the lemma on `KU` is, it proves the same corollary: its guard matches the branch's
`K(s)`, and its filter holds. -/
theorem leak_needs_reveal_K_eq :
    model.Holds (tamarinFormula
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r) := by
  certify with [ReusableLemma.ofTextbook
    ((model_holds_iff (by decide +kernel)).mp secrecy_K_eq)]

open Lean Meta in
run_meta do
  for thm in [``secrecy_K_ordered, ``secrecy_K_ordered_honest, ``secrecy_K_eq,
      ``Tamalean.Test.Reuse.Lemmas.secrecy_K] do
    let consts ← proofConstants thm
    for c in [``TextbookAttacker.holds_iff, ``checkLeafPlan_sound] do
      -- the plan checker's theorem, or its form with the graph sources the model's table is
      unless (withFramed c ++ withFramed (c.appendAfter "_graph")).any consts.contains do
        throwError "the proof of {thm} does not mention {c}"

/-- **`first_payload_pair` restated over `K` is false**: the attacker pairs `'1'` with a public
name and sends the pair, and never sends the name alone.  The lemma on `KU` says that he knows
the payload, which no lemma over `K` says: it stays a lemma against the registry's attacker
(`CertifiedProofs.first_payload_pair`). -/
theorem first_payload_pair_over_K_false :
    ¬ model.Holds (tamarinFormula
      All x #i. K(⟨"1", x⟩) @ #i
        ==> (Ex #j. K(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  certify

/-- So are the other lemmas of MinimalPSK whose consequent says that the attacker knows a message:
`CertifiedProofs.first_message_payload` (he encrypts a pair he built, and sends the ciphertext
alone), … -/
theorem first_message_payload_over_K_false :
    ¬ model.Holds (tamarinFormula
      All x k #i. K(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. K(x) @ #j)) := by
  certify

/-- …`CertifiedProofs.reply_payload_pair`, … -/
theorem reply_payload_pair_over_K_false :
    ¬ model.Holds (tamarinFormula
      All y #i. K(⟨"2", h(y)⟩) @ #i
        ==> (Ex #j. K(h(y)) @ #j) | (Ex I R #j. Running("I", "R", ⟨⟨I, R⟩, y⟩) @ #j)) := by
  certify

/-- …and `Tamalean.Test.Reuse.Lemmas.first_message_KU` (he never sends the key). -/
theorem first_message_KU_over_K_false :
    ¬ model.Holds (tamarinFormula
      All x k #i. K(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. K(k) @ #j)) := by
  certify

end Restated

section RestatedChain

open Tamalean.Test.Checker.Chains.ChainOrigin

/-- **`chain_origin.spthy`'s `got_origin` restated over `K` is false**: the attacker hashes a name
he knows and sends the hash alone.  The lemma on `KU` is proved against the registry's attacker
(`Tamalean.Test.Checker.Chains.ChainOrigin.got_origin`). -/
theorem got_origin_over_K_false :
    ¬ model.Holds (tamarinFormula
      All x #i. Got(h(x)) @ #i
        ==> (Ex #j. Sent(x) @ #j & #j < #i) | (Ex #k. K(x) @ #k & #k < #i)) := by
  certify

end RestatedChain

/-! ## Reusing a lemma proved against the textbook attacker -/

section Reuse

open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK

/-- A lemma proved against the textbook attacker, as a lemma to seed: it holds on every trace of
the registry's attacker, by the bridge one way. -/
@[expose] def registerUnique : ReusableLemma registry :=
  ReusableLemma.ofTextbook
    ((model_holds_iff (by decide +kernel)).mp register_fresh_unique)

example : registerUnique.Holds := ReusableLemma.ofTextbook_holds _ _

/-- Seeded, it closes its own statement at once. -/
example :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  certify with [registerUnique]

end Reuse

/-! ## The case studies -/

section CaseStudies

open Tamalean.Examples

/-- `dh.spthy`'s sources lemma `types` is about `KU`: the bridge from the textbook attacker does
not take its formula, for that reason alone.  So the reader states it over the model's
non-redundant traces, Tamarin's reading of a lemma about `KU` (`restating_non_redundant [types]`),
as a helper lemma that prunes the search (`Examples/DH/Types.lean`). -/
example : DH.Types.typesFormula.stuckInvariantB = false ∧
    DH.Types.typesFormula.mentionsKU = true ∧
    ((DH.Types.typesFormula.toNNF true).timeGuarded &&
      (DH.Types.typesFormula.toNNF true).closed &&
      DH.Types.typesFormula.constructorOnly &&
      !DH.Types.typesFormula.quantifiesPub) = true := by decide

section TypesOverK

open DH.Dh

abbrev Term := protocolSig.GTerm

private def A : Term := .const "A"
private def B : Term := .const "B"
private def skA : Term := .fresh 0
private def skB : Term := .fresh 1
private def ridA : Term := .fresh 2
private def x : Term := .fresh 3
private def Y : Term := .const "y"
private def gx : Term := .func .exp [.const "g", x]
/-- The first-flight payload with a share of the attacker's choice, which he signs himself. -/
private def forged : Term := .func .format [.const "0", B, A, gx, Y]

/-- **The attack on `types` restated over `K`**: the attacker corrupts the responder's key, signs
a first-flight payload with a share `'y'` of his own, and sends the signed message.  The initiator
accepts it (`IN_ALICE('y', …)`); the attacker never sent `'y'` alone, and no responder sent the
payload. -/
def typesAttack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [skA]), ("Register_key", [skA, A]), ("fr", [skB]), ("Register_key", [skB, B]),
   ("fr", [ridA]), ("Alice_init", [ridA, A, skA, B, skB]),
   ("fr", [x]), ("Alice_send", [ridA, A, B, skA, skB, x]),
   ("Corrupt_Ltk", [B, skB]),
   ("irecv", [gx]), ("coerce", [gx]),
   ("irecv", [skB]), ("coerce", [skB]),
   ("pub", [.const "0"]), ("pub", [B]), ("pub", [A]), ("pub", [Y]),
   ("ku_format", [.const "0", B, A, gx, Y]), ("ku_sign", [forged, skB]),
   ("isend", [.func .sign [forged, skB]]),
   ("Alice_recvAndSend", [ridA, A, B, skA, skB, x, Y])]

/-- **`dh.spthy`'s `types` restated over `K` is false**, against the textbook attacker of the model
with every upstream equation: the lemma says that the attacker knew the share before, which over
`K` reads that he sent it alone.  So `types` stays a lemma on `KU`, over the model's non-redundant
traces.  The trace is one of the registry's attacker, written by hand, which `witness` takes to the
textbook attacker by the bridge one way. -/
theorem types_over_K_false :
    ¬ model.Holds (tamarinFormula All y m #i. IN_ALICE(y, m) @ #i
        ==> (Ex #j. K(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)) := by
  witness typesAttack

end TypesOverK

/-- The five security lemmas' formulas meet the bridge's side condition. -/
example : [Test.Frontend.DHModel.niAgreementInitFormula,
    Test.Frontend.DHModel.iAgreementInitFormula, Test.Frontend.DHModel.niAgreementRespFormula,
    Test.Frontend.DHModel.iAgreementRespFormula,
    Test.Frontend.DHModel.forwardSecrecyFormula].all (·.stuckInvariantB) = true := by decide

/-- LAK06's lemmas are the model's statements, against the textbook attacker. -/
example : Xor.Properties.noninjectiveagreementTAG =
    Xor.LAK06.model.Holds Xor.Properties.noninjectiveagreementTAGFormula := rfl
example : Xor.Properties.executable =
    Xor.LAK06.model.Sat Xor.Properties.executableFormula := rfl

end CaseStudies

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.Frontend.register_fresh_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms register_fresh_unique

/--
info: 'Tamalean.Test.Textbook.Frontend.secrecy_K_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secrecy_K_ordered

/--
info: 'Tamalean.Test.Textbook.Frontend.secrecy_K_ordered_honest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secrecy_K_ordered_honest

/--
info: 'Tamalean.Test.Textbook.Frontend.secrecy_K_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secrecy_K_eq

/--
info: 'Tamalean.Test.Textbook.Frontend.first_payload_pair_over_K_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_payload_pair_over_K_false

-- The five other restatements that are false, each by a trace the kernel checked.
open Lean in
run_meta do
  for thm in [``first_message_payload_over_K_false, ``reply_payload_pair_over_K_false,
      ``first_message_KU_over_K_false, ``got_origin_over_K_false, ``types_over_K_false] do
    let axioms ← collectAxioms thm
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "{thm} depends on {axioms}"

/--
info: 'Tamalean.Test.Reuse.Lemmas.secrecy_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Test.Reuse.Lemmas.secrecy_K

/--
info: 'Tamalean.Engine.ReusableLemma.ofTextbook_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReusableLemma.ofTextbook_holds

/--
info: 'Tamalean.Examples.DH.Proofs.forward_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Proofs.forward_secrecy

/--
info: 'Tamalean.Examples.DH.Proofs.exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Proofs.exec

/--
info: 'Tamalean.Examples.DH.Types.types' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Types.types

/--
info: 'Tamalean.Examples.Xor.Lemmas.noninjectiveagreementTAG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.Xor.Lemmas.noninjectiveagreementTAG

/--
info: 'Tamalean.Examples.Minimal.CertifiedProofs.nonce_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.Minimal.CertifiedProofs.nonce_secrecy

end Tamalean.Test.Textbook.Frontend
