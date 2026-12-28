module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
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
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties

/-!
# The seed of a lemma

`certify` and `certify_all_traces` enter a goal by the seed of its lemma, `Seed.seedOf φ`, which
the kernel evaluates, and the theorem that a trace realizes the seed where it violates the lemma
(`Seed.holdsNonRedundant_of_seedOf`, `Seed.holds_of_seedOf`).  The tactic still reflects the goal
into its seed (`reflectSeed`), and keeps the reflected seed where the two differ.  This file
checks

* that the two seeds are one on lemmas of every shape `seedOf` follows: time equations solved by
  substitution, a time point that only a conjunct other than an observation mentions, quantifiers
  inside the consequent, a negated consequent, message equations and an equation whose two sides are
  one, over non-redundant traces and over every trace, and a lemma against the textbook attacker;
* that the entry of `certify` is the theorem on the seed of the lemma: its proof names
  `Seed.holdsNonRedundant_of_seedOf`;
* that where the two differ, on a lemma that is not closed, the tactic keeps the reflected seed,
  and `tamalean.seedReport` says so.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.Seed

open Lean Meta Elab Tactic Tamalean.Metatheory Tamalean.Engine
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- `seed_of_lemma` reports, as an error, whether the seed of the goal's lemma (`Seed.seedOf`, as
the kernel evaluates it) is the seed the tactics reflect from the goal (`reflectSeed`), over
non-redundant traces as `certify` enters it, or over every trace (`seed_of_lemma all`) as
`certify_all_traces` does. -/
elab "seed_of_lemma" all:(&" all")? : tactic => do
  let overEveryTrace := all.isSome
  -- a lemma of a model, through its bridge, as `certify` takes it
  Tamalean.Engine.Tactics.ModelBridge.bridgeGoal "seed_of_lemma"
  let gc ← checkerGoal "seed_of_lemma" overEveryTrace (← getMainGoal)
  let ofLemma? ← seedOfStatement? (← gc.getType)
  let (fvars, hAnd, g2) ← enterCheckerStatement gc (nonRedundant := !overEveryTrace)
  let reflected ← g2.withContext do
    let s ← reflectSeed "seed_of_lemma" g2 fvars hAnd #[]
    literalCtx s.sig s.seed
  match ofLemma? with
  | some (_, _, _, _, seed) =>
      if ← isDefEq seed reflected then
        throwError m!"the seed of the lemma is the reflected seed:{indentExpr seed}"
      else throwError "the seed of the lemma differs from the reflected seed"
  | none => throwError "the goal has no seed of a lemma"

tamarin_theory SeedShapes
rule R:
  [ In(z) ] --[ A(z), B(z) ]-> [ ]
end

/-! Time equations solved by substitution, an equation whose two sides are one, which `simp`
turns into `True`, a quantifier in the consequent, and a concrete pair. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 0 }]) { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.B [GTerm.metaVar { val := 1 }]) { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true (FormulaAtom.mEq (GTerm.metaVar { val := 0 }) (GTerm.metaVar { val := 1 }))),
    Constraint.formula
      (NNFFormula.tt.or
        ((NNFFormula.allT { val := 1 }
              (NNFFormula.atom false
                (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 1 }])
                  { val := 1 }))).or
          (NNFFormula.atom false
            (FormulaAtom.mEq
              (GTerm.func ⟨{ name := "pair", arity := 2 }, ⋯⟩ [GTerm.metaVar { val := 0 }, GTerm.const "c"])
              (GTerm.metaVar { val := 1 })))))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (tamarinFormula All a b #i #j. A(a) @ #i & B(b) @ #j & a = b & #j = #i ==>
      not (a = a) & (Ex #k. A(b) @ #k) & ⟨a, "c"⟩ = b) := by
  seed_of_lemma

/-! A chain of time equations keeps the time point of the earliest observation, so that the
observations of `A` and `B` share a slot; the negated consequent is at the slot of `#l`. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 0 }]) { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.B [GTerm.metaVar { val := 0 }]) { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 0 }]) { val := 1 })),
    Constraint.formula (NNFFormula.atom true (FormulaAtom.tLt { val := 0 } { val := 1 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 0 }]) { val := 1 }))]
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (tamarinFormula All a #i #j #k #l. A(a) @ #i & #j = #k & B(a) @ #k & #i = #j & A(a) @ #l
      & #i < #l ==> not (A(a) @ #l)) := by
  seed_of_lemma

/-! A negated consequent, over every trace. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 0 }]) { val := 0 })),
    Constraint.formula
      (NNFFormula.exT { val := 1 }
        (NNFFormula.atom true
          (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.B [GTerm.metaVar { val := 0 }]) { val := 1 })))]
-/
#guard_msgs in
example : ModuloTheory.Holds SeedShapes.registry
    (tamarinFormula All a #i. A(a) @ #i ==> not (Ex #j. B(a) @ #j)) := by
  seed_of_lemma all

/-! MinimalPSK's nonce secrecy, stated against the textbook attacker: the seed is the one of the
formula the bridge leaves. -/

/--
error: the seed of the lemma is the reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action
          (GAction.ProtoAction Examples.Minimal.MinimalPSK.Action.Secret
            [GTerm.metaVar { val := 0 }, GTerm.metaVar { val := 1 }, GTerm.metaVar { val := 2 }])
          { val := 0 })),
    Constraint.formula
      ((NNFFormula.exT { val := 1 }
            (NNFFormula.atom true (FormulaAtom.action (GAction.K (GTerm.metaVar { val := 2 })) { val := 1 }))).and
        (NNFFormula.allM VarSort.msg { val := 3 }
          (NNFFormula.allT { val := 1 }
            ((NNFFormula.atom false
                  (FormulaAtom.action
                    (GAction.ProtoAction Examples.Minimal.MinimalPSK.Action.Reveal [GTerm.metaVar { val := 3 }])
                    { val := 1 })).or
              (NNFFormula.atom false
                (FormulaAtom.action
                  (GAction.ProtoAction Examples.Minimal.MinimalPSK.Action.Honest [GTerm.metaVar { val := 3 }])
                  { val := 0 }))))))]
-/
#guard_msgs in
example : Tamalean.Examples.Minimal.Properties.nonceSecrecyProperty := by
  seed_of_lemma

/-! ## The entry of `certify` -/

/-- A lemma `certify` proves. -/
theorem noSecondSlot : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (tamarinFormula All a #i. A(a) @ #i ==> Ex #j. B(a) @ #j) := by
  certify

/-! **The entry is the theorem on the seed of the lemma**: the proof names it. -/

/-- The constants the proof of `n` names, with those of the auxiliary declarations it names, which
the elaborator makes from parts of the proof, under `n`'s name. -/
meta partial def usedConstants (n : Name) : MetaM (Array Name) := do
  let some c := (← getEnv).find? n | return #[]
  let used := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let mut all := used
  for m in used do
    if n.isPrefixOf m && m != n then all := all ++ (← usedConstants m)
  return all

/-- info: true -/
#guard_msgs in
#eval show MetaM Bool from do
  return (← usedConstants ``noSecondSlot).contains
    ``Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_of_seedOf

/-! ## Where the two seeds differ

A lemma whose antecedent mentions a free message variable is not closed: the reflection reads the
variable's value under the empty valuation, a public name, and the seed of the lemma keeps the
variable.  `certify` keeps the reflected seed, and its own proof of the entry. -/

set_option tamalean.seedReport true in
/--
info: certify: the seed of the lemma differs from the reflected seed, which the tactic keeps.
The seed of the lemma:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.metaVar { val := 5 }]) { val := 0 })),
    Constraint.formula NNFFormula.ff]
The reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GAction.ProtoAction SeedShapes.Action.A [GTerm.const ""]) { val := 0 })),
    Constraint.formula NNFFormula.ff]
---
warning: certify: this lemma is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- its formula is not closed: `?5` occurs free in it.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs in
example : ModuloTheory.HoldsNonRedundant SeedShapes.registry
    (.allT ⟨0⟩ (.imp (.action (.ProtoAction .A [.metaVar ⟨5⟩]) ⟨0⟩) .tt)) := by
  certify

end Tamalean.Test.Search.Seed
