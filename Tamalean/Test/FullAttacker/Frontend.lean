module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.Minimal.CertifiedProofs
public import Tamalean.Examples.DH
public import Tamalean.Examples.Xor
public import Tamalean.Test.Spthy.SpthyReader
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Reuse.Lemmas
public import Tamalean.Test.Checker.Chains
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Examples.DH
meta import Tamalean.Examples.Xor
meta import Tamalean.Test.Spthy.SpthyReader
meta import Tamalean.Test.Semantics.RenamingInvariance
meta import Tamalean.Test.Reuse.Lemmas
meta import Tamalean.Test.Checker.Chains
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
import all Tamalean.Examples.DH
import all Tamalean.Examples.DH.Certified
import all Tamalean.Examples.DH.ExposureLaw
import all Tamalean.Examples.DH.Lemmas
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.DH.Modulo
import all Tamalean.Examples.DH.PossibilityLaw
import all Tamalean.Examples.DH.Properties
import all Tamalean.Examples.DH.SignatureCheck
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
import all Tamalean.Test.Checker.Chains
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Reuse.Lemmas
import all Tamalean.Test.Semantics.RenamingInvariance
import all Tamalean.Test.Spthy.DeepDestructors
import all Tamalean.Test.Spthy.MinimalSpthy
import all Tamalean.Test.Spthy.SpthyReader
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
import all Tamalean.Theories.DHGroup.Exposure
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
import all Tamalean.Theories.Xor.Extraction
import all Tamalean.Theories.Xor.FreshSubterm
import all Tamalean.Theories.Xor.LeafAttr
import all Tamalean.Theories.Xor.Leaves
import all Tamalean.Theories.Xor.NormalDeduction
import all Tamalean.Theories.Xor.Normalize
import all Tamalean.Theories.Xor.NormalizeSpec
import all Tamalean.Theories.Xor.Swap
import all Tamalean.Theories.Xor.Theory

/-!
# The frontend states a model's lemmas against the full attacker

`tamarinProperty` and the `.spthy` reader state a lemma against the full attacker, which applies
every function symbol, destructors included, as Tamarin's does
(`ModuloTheory.Holds registry.withDestructorConstructions φ`, and `ModuloTheory.Sat` over the same
registry for an exists-trace lemma).  The tactics search and check against the registry's attacker,
and take a lemma there through the bridge (`ModuloTheory.holds_withDestructorConstructions_iff`),
or refuse it.  `Tactics.lean` checks the tactics on statements written out; this file checks what
the frontend states, and what follows for the lemmas of the examples:

* the statements of `tamarinProperty` and of the reader, by `rfl`, and those of the case studies;
* a lemma stated with `tamarinProperty`, and one read from a `.spthy` file, proved by bare
  `certify`: the proof goes through the bridge to the registry's attacker, and then through the
  one to its non-redundant traces;
* a lemma the bridge does not take, refused with what fails: one on `KU`, written with
  `tamarinProperty`, for `certify` and for `certify_all_traces`.  The same formula against the
  registry's attacker, stated explicitly, is proved as before;
* a lemma on `KU` read from a file, which the reader states over the registry's non-redundant
  traces, as Tamarin reads it: `certify` takes it there, and finds the attack Tamarin finds;
* lemmas on `KU` restated over `K`, the action of the attacker sending a message, which is how a
  lemma against the full attacker mentions the attacker: where `KU` is in the antecedent alone
  the restatement is a lemma, which `certify` proves; where the consequent says that the attacker
  knows a message it is another lemma, and false, by an attack: `certify` finds it for the four
  such lemmas of MinimalPSK and for `chain_origin.spthy`'s `got_origin`, and `witness` checks one
  written by hand for `dh.spthy`'s sources lemma `types`;
* an attack on a lemma on `KU`, and a witness of an exists-trace lemma on it, against the full
  attacker: a trace of the registry's attacker, by the inclusion;
* a lemma proved against the full attacker, reused (`ReusableLemma.ofFullAttacker`);
* the case studies: every lemma of `dh.spthy` and of `LAK06.spthy` but the sources lemma `types`
  is stated against the full attacker;
* the axioms.
-/

public section

namespace Tamalean.Test.FullAttacker.Frontend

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

/-! ## The statements -/

section Statements

open Tamalean.Examples.Minimal.MinimalPSK

/-- `tamarinProperty` states the formula `tamarinFormula` builds, against the full attacker. -/
example :
    (tamarinProperty All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) =
    ModuloTheory.Holds registry.withDestructorConstructions
      (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := rfl

/-- The full registry is the registry's rules, then a construction rule for each of the model's
destructors. -/
example : (registry.withDestructorConstructions.rules.drop registry.rules.length).map
    (·.rule.name) = ["ku_fst", "ku_snd", "ku_sdec"] := by decide +kernel

/-- So does the reader, for a lemma over every trace and for an exists-trace lemma. -/
example : Tamalean.Test.Spthy.MinimalExample.Lemmas.nonce_secrecy =
    ModuloTheory.Holds Tamalean.Test.Spthy.MinimalExample.registry.withDestructorConstructions
      (formula_of% Tamalean.Test.Spthy.MinimalExample.Lemmas.nonce_secrecy) := rfl

example : Tamalean.Test.Spthy.MinimalExample.Lemmas.executable =
    ModuloTheory.Sat Tamalean.Test.Spthy.MinimalExample.registry.withDestructorConstructions
      (formula_of% Tamalean.Test.Spthy.MinimalExample.Lemmas.executable) := rfl

end Statements

/-! ## A lemma through the bridge, by `certify` -/

section Bridged

open Tamalean.Examples.Minimal.MinimalPSK

/-- **A lemma stated with `tamarinProperty`, by bare `certify`.** -/
theorem register_fresh_unique :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  certify

-- The proofs go through the bridge to the registry's attacker, with the requirements the frontend
-- declared, and then through the checker over non-redundant traces: this lemma's, the lemma the
-- reader read from `formulas.spthy`, and nonce secrecy of MinimalPSK.
open Lean Meta in
run_meta do
  for thm in [``register_fresh_unique, ``Tamalean.Test.Spthy.SpthyReader.precedence,
      ``Tamalean.Examples.Minimal.CertifiedProofs.nonce_secrecy] do
    let consts ← proofConstants thm
    for c in [``ModuloTheory.holds_withDestructorConstructions_iff, ``checkLeafPlan_sound,
        ``FullAttackerRequirements.requirements] do
      -- the plan checker's theorem, or its form with the graph sources the model's table is
      unless consts.contains c || consts.contains (c.appendAfter "_graph") do
        throwError "the proof of {thm} does not mention {c}"

end Bridged

/-! ## A lemma the bridge does not take

A lemma on `KU` against the full attacker: the tactics refuse it before any search, and say how to
state it against the registry's attacker.  So stated, explicitly, it is proved as before. -/

section Refused

open Tamalean.Examples.Minimal.MinimalPSK

/--
error: certify: this lemma is stated against the full attacker, which also applies destructors
(`registry.withDestructorConstructions`), and the bridge to the registry's attacker, where
`certify` works, does not apply to it: its formula mentions `KU`.
Against the registry's attacker the bridge to non-redundant traces does not apply either, and
`certify` works over non-redundant traces only.  Either state the lemma over the registry's
non-redundant traces, as `ModuloTheory.HoldsNonRedundant registry φ`, or against the registry's
attacker over every trace (`ModuloTheory.Holds registry φ`), and prove it with
`certify_all_traces`.
-/
#guard_msgs in
example :
    tamarinProperty
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) := by
  certify

/--
error: certify_all_traces: this lemma is stated against the full attacker, which also applies
destructors (`registry.withDestructorConstructions`), and the bridge to the registry's attacker,
where `certify_all_traces` works, does not apply to it: its formula mentions `KU`.
State the lemma against the registry's attacker (`ModuloTheory.Holds registry φ`), and prove it
there with `certify_all_traces`.
-/
#guard_msgs in
example :
    tamarinProperty
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) := by
  certify_all_traces

/-- **The same formula, stated explicitly against the registry's attacker**, as the refusal says:
proved over every trace, as before (`CertifiedProofs.first_payload_pair`). -/
example :
    ModuloTheory.Holds registry (tamarinFormula
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j)) := by
  certify_all_traces

end Refused

/-! ## A lemma on `KU` read from a file

The reader states a lemma that mentions `KU` over the registry's non-redundant traces, as Tamarin
reads it, so `certify` takes it as it is.  `formulas.spthy`'s `iff` is false there: the attacker
knows the hash `Start` outputs without sending it.  Tamarin 1.12.0 falsifies it too (4 steps). -/

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma's formula and passes the model's redundancy criteria, the built-in ones, which `Witness.nonRedundantB` decides
attack trace (4 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. Start: [Fr(~0)] --[Start(~0), Tag(h(~0), $one)]-> [Out(h(~0))]
  2. irecv: [Out(h(~0))] --[]-> [KD(h(~0))]
  3. coerce: [KD(h(~0))] --[KU(h(~0))]-> [KU(h(~0))]
-/
#guard_msgs in
example : Tamalean.Test.Spthy.SpthyReader.SpthyFormulas.Lemmas.iff := by
  certify

/-! ## Lemmas on `KU`, restated over `K`

A lemma against the full attacker mentions the attacker through `K`, the action of the attacker
sending a message.  Where a lemma on `KU` has it in the antecedent alone, the restatement over `K`
is a lemma against the full attacker, which `certify` proves through the bridges: the four such
lemmas of the tests are restated here (`Tamalean.Test.Reuse.Lemmas.secrecy_K` is `secrecy_KU` so
restated).  The lemmas on `KU` stay next to them, stated against the registry's attacker: they
are what the tests of the search on a `KU` guard run on.  Where a lemma's consequent says that the
attacker knows a message, the restatement says that he sends it, which is another lemma, and
false. -/

section Restated

open Tamalean.Examples.Minimal.MinimalPSK

/-- **`secrecy_KU_ordered` restated over `K`**: an initiator's nonce is sent by the attacker only
after a reveal of the initiator's key.  The lemma on `KU` orders the reveal before the attacker's
first knowledge of the nonce (`Tamalean.Test.Reuse.Lemmas.secrecy_KU_ordered`, against the
registry's attacker); this one orders it before his sending it, which is what a lemma against the
full attacker can say, and what follows from the other. -/
theorem secrecy_K_ordered :
    tamarinProperty
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & K(n) @ #j
        ==> Ex #r. Reveal(I) @ #r & #r < #j := by
  certify

/-- **`secrecy_KU_ordered_honest` restated over `K`**: the same over any honest agent of the
session (`Tamalean.Test.Reuse.Lemmas.secrecy_KU_ordered_honest` is the lemma on `KU`). -/
theorem secrecy_K_ordered_honest :
    tamarinProperty
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & K(n) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i & #r < #j := by
  certify

/-- **`secrecy_KU_eq` restated over `K`**: the secret and the message the attacker sends, joined
by an equality (`Tamalean.Test.DSL.Equalities.secrecy_KU_eq` is the lemma on `KU`). -/
theorem secrecy_K_eq :
    tamarinProperty
      All A B s t #i #j. Secret(A, B, s) @ #i & K(t) @ #j & s = t
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i := by
  certify

/-- Reused as the lemma on `KU` is, it proves the same corollary: its guard matches the branch's
`K(s)`, and its filter holds. -/
theorem leak_needs_reveal_K_eq :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  certify with [ReusableLemma.ofFullAttacker
    (show ModuloTheory.Holds registry.withDestructorConstructions _ from secrecy_K_eq)]

open Lean Meta in
run_meta do
  for thm in [``secrecy_K_ordered, ``secrecy_K_ordered_honest, ``secrecy_K_eq,
      ``Tamalean.Test.Reuse.Lemmas.secrecy_K] do
    let consts ← proofConstants thm
    for c in [``ModuloTheory.holds_withDestructorConstructions_iff, ``checkLeafPlan_sound] do
      -- the plan checker's theorem, or its form with the graph sources the model's table is
      unless consts.contains c || consts.contains (c.appendAfter "_graph") do
        throwError "the proof of {thm} does not mention {c}"

/-- **`first_payload_pair` restated over `K` is false**: the attacker pairs `'1'` with a public
name and sends the pair, and never sends the name alone.  The lemma on `KU` says that he knows
the payload, which no lemma over `K` says: it stays a lemma against the registry's attacker
(`CertifiedProofs.first_payload_pair`). -/
theorem first_payload_pair_over_K_false :
    ¬ tamarinProperty
      All x #i. K(⟨"1", x⟩) @ #i
        ==> (Ex #j. K(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) := by
  certify

/-- So are the other lemmas of MinimalPSK whose consequent says that the attacker knows a message:
`CertifiedProofs.first_message_payload` (he encrypts a pair he built, and sends the ciphertext
alone), … -/
theorem first_message_payload_over_K_false :
    ¬ tamarinProperty
      All x k #i. K(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. K(x) @ #j) := by
  certify

/-- …`CertifiedProofs.reply_payload_pair`, … -/
theorem reply_payload_pair_over_K_false :
    ¬ tamarinProperty
      All y #i. K(⟨"2", h(y)⟩) @ #i
        ==> (Ex #j. K(h(y)) @ #j) | (Ex I R #j. Running("I", "R", ⟨⟨I, R⟩, y⟩) @ #j) := by
  certify

/-- …and `Tamalean.Test.Reuse.Lemmas.first_message_KU` (he never sends the key). -/
theorem first_message_KU_over_K_false :
    ¬ tamarinProperty
      All x k #i. K(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. K(k) @ #j) := by
  certify

end Restated

section RestatedChain

open Tamalean.Test.Checker.Chains.ChainOrigin

/-- **`chain_origin.spthy`'s `got_origin` restated over `K` is false**: the attacker hashes a name
he knows and sends the hash alone.  The lemma on `KU` is proved as the reader states it, over the
non-redundant traces (`Tamalean.Test.Checker.Chains.ChainOrigin.got_origin_read`), and against
the registry's attacker over every trace (`Tamalean.Test.Checker.Chains.ChainOrigin.got_origin`).
-/
theorem got_origin_over_K_false :
    ¬ tamarinProperty
      All x #i. Got(h(x)) @ #i
        ==> (Ex #j. Sent(x) @ #j & #j < #i) | (Ex #k. K(x) @ #k & #k < #i) := by
  certify

end RestatedChain

/-! ## Traces against the full attacker, whatever the formula mentions

An attack on a lemma and a witness of an exists-trace lemma are traces of the registry's attacker,
and so of the full attacker (the inclusion), for every formula: one on `KU` too. -/

section Traces

open Tamalean.Examples.Minimal.MinimalPSK

/-- An attack on a lemma on `KU`, stated with `tamarinProperty`: the attacker knows a public name
he never sends.  `certify` finds the trace against the registry's attacker and lifts it. -/
theorem attacker_name_not_sent :
    ¬ tamarinProperty All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j := by
  certify

open Lean Meta in
run_meta do
  let consts ← proofConstants ``attacker_name_not_sent
  unless consts.contains ``ModuloTheory.not_holds_withDestructorConstructions_of_not_holds do
    throwError "the attack is not lifted by the inclusion"

/-- The same by a trace written by hand, which `witness` checks against the full registry: its
steps name the registry's rules, which keep their indices. -/
example : ¬ tamarinProperty All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j := by
  witness Witness.ofNamed registry [("pub", [.const "A"])]

end Traces

/-! ## Reusing a lemma proved against the full attacker -/

section Reuse

open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK

/-- A lemma proved against the full attacker, as a lemma to seed: it holds on every trace of the
registry's attacker, by the inclusion. -/
@[expose] def registerUnique : ReusableLemma registry :=
  ReusableLemma.ofFullAttacker
    (show ModuloTheory.Holds registry.withDestructorConstructions _ from register_fresh_unique)

example : registerUnique.Holds := ReusableLemma.ofFullAttacker_holds _ _

/-- Seeded, it closes its own statement at once. -/
example :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  certify with [registerUnique]

end Reuse

/-! ## The case studies -/

section CaseStudies

open Tamalean.Examples

/-- `dh.spthy`'s security lemmas and `exec` are stated against the full attacker of the model with
every upstream equation. -/
example : DH.Properties.forwardSecrecy =
    ModuloTheory.Holds DH.DH.registry.withDestructorConstructions
      DH.Properties.forwardSecrecyFormula := rfl
example : DH.Properties.iAgreementInit =
    ModuloTheory.Holds DH.DH.registry.withDestructorConstructions
      DH.Properties.iAgreementInitFormula := rfl
example : DH.Properties.exec =
    ModuloTheory.Sat DH.DH.registry.withDestructorConstructions DH.Properties.execFormula := rfl

/-- Its sources lemma `types` is about `KU`, and is stated against the registry's attacker: the
bridge does not take its formula, for that reason alone. -/
example : DH.Properties.types =
    ModuloTheory.Holds DH.DH.registry DH.Properties.typesFormula := rfl
example : DH.Properties.typesFormula.stuckInvariantB = false ∧
    DH.Properties.typesFormula.mentionsKU = true ∧
    ((DH.Properties.typesFormula.toNNF true).timeGuarded &&
      (DH.Properties.typesFormula.toNNF true).closed &&
      DH.Properties.typesFormula.constructorOnly &&
      !DH.Properties.typesFormula.quantifiesPub) = true := by decide

section TypesOverK

open DH.DH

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

/-- **`dh.spthy`'s `types` restated over `K` is false**, against the full attacker of the model
with every upstream equation: the lemma says that the attacker knew the share before, which over
`K` reads that he sent it alone.  So `types` stays a lemma on `KU`, against the registry's
attacker. -/
theorem types_over_K_false :
    ¬ tamarinProperty All y m #i. IN_ALICE(y, m) @ #i
        ==> (Ex #j. K(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j) := by
  witness typesAttack

end TypesOverK

/-- The five security lemmas' formulas meet the bridge's side condition. -/
example : [DH.Properties.niAgreementInitFormula, DH.Properties.iAgreementInitFormula,
    DH.Properties.niAgreementRespFormula, DH.Properties.iAgreementRespFormula,
    DH.Properties.forwardSecrecyFormula].all (·.stuckInvariantB) = true := by decide

/-- LAK06's lemmas are stated against the full attacker. -/
example : Xor.Properties.noninjectiveagreementTAG =
    ModuloTheory.Holds Xor.LAK06.registry.withDestructorConstructions
      Xor.Properties.noninjectiveagreementTAGFormula := rfl
example : Xor.Properties.executable =
    ModuloTheory.Sat Xor.LAK06.registry.withDestructorConstructions
      Xor.Properties.executableFormula := rfl

end CaseStudies

/-! ## Axioms -/

/--
info: 'Tamalean.Test.FullAttacker.Frontend.register_fresh_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms register_fresh_unique

/--
info: 'Tamalean.Test.FullAttacker.Frontend.secrecy_K_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secrecy_K_ordered

/--
info: 'Tamalean.Test.FullAttacker.Frontend.secrecy_K_ordered_honest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secrecy_K_ordered_honest

/--
info: 'Tamalean.Test.FullAttacker.Frontend.secrecy_K_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secrecy_K_eq

/--
info: 'Tamalean.Test.FullAttacker.Frontend.first_payload_pair_over_K_false' depends on axioms: [propext,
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
info: 'Tamalean.Test.FullAttacker.Frontend.attacker_name_not_sent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms attacker_name_not_sent

/--
info: 'Tamalean.Test.Reuse.Lemmas.secrecy_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Test.Reuse.Lemmas.secrecy_K

/--
info: 'Tamalean.Core.ReusableLemma.ofFullAttacker_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ReusableLemma.ofFullAttacker_holds

/--
info: 'Tamalean.Examples.DH.Modulo.holds_full_of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Modulo.holds_full_of_base

/--
info: 'Tamalean.Examples.DH.Lemmas.forward_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Lemmas.forward_secrecy

/--
info: 'Tamalean.Examples.DH.Lemmas.exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Lemmas.exec

/--
info: 'Tamalean.Examples.DH.Certified.exec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Examples.DH.Certified.exec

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

end Tamalean.Test.FullAttacker.Frontend
