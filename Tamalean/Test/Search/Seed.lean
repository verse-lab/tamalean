module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
import all Tamalean.Core
import all Tamalean.Core.EngineNames
import all Tamalean.Core.Textbook.DestructorConstructions.Bridge
import all Tamalean.Core.Textbook.DestructorConstructions.Inclusion
import all Tamalean.Core.Textbook.DestructorConstructions.Instance
import all Tamalean.Core.Textbook.DestructorConstructions.Origin
import all Tamalean.Core.Textbook.DestructorConstructions.Registry
import all Tamalean.Core.Textbook.RenamingInvarianceSound
import all Tamalean.Core.Textbook.DestructorConstructions.Requirements
import all Tamalean.Core.Textbook.DestructorConstructions.Simulation
import all Tamalean.Core.Textbook.DestructorConstructions.Swap
import all Tamalean.Core.Textbook.DestructorConstructions.Union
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

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Search.Seed

open Lean Meta Elab Tactic Tamalean.Core Tamalean.Core.Refutation.Checker

/-- `seed_of_lemma` reports, as an error, whether the seed of the goal's lemma (`Seed.seedOf`, as
the kernel evaluates it) is the seed the tactics reflect from the goal (`reflectSeed`), over
non-redundant traces as `certify` enters it, or over every trace (`seed_of_lemma all`) as
`certify_all_traces` does. -/
elab "seed_of_lemma" all:(&" all")? : tactic => do
  let overEveryTrace := all.isSome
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
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.B [GTermPattern.metaVar { val := 1 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true (FormulaAtom.mEq (GTermPattern.metaVar { val := 0 }) (GTermPattern.metaVar { val := 1 }))),
    Constraint.formula
      (NNFFormula.tt.or
        ((NNFFormula.allT { val := 1 }
              (NNFFormula.atom false
                (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 1 }])
                  { val := 1 }))).or
          (NNFFormula.atom false
            (FormulaAtom.mEq
              (GTermPattern.func SeedShapes.Fun.pair [GTermPattern.metaVar { val := 0 }, GTermPattern.const "c"])
              (GTermPattern.metaVar { val := 1 })))))]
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
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.B [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 1 })),
    Constraint.formula (NNFFormula.atom true (FormulaAtom.tLt { val := 0 } { val := 1 })),
    Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 1 }))]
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
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 0 }])
          { val := 0 })),
    Constraint.formula
      (NNFFormula.exT { val := 1 }
        (NNFFormula.atom true
          (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.B [GTermPattern.metaVar { val := 0 }])
            { val := 1 })))]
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
          (GActionPattern.ProtoAction Examples.Minimal.MinimalPSK.Action.Secret
            [GTermPattern.metaVar { val := 0 }, GTermPattern.metaVar { val := 1 }, GTermPattern.metaVar { val := 2 }])
          { val := 0 })),
    Constraint.formula
      ((NNFFormula.exT { val := 1 }
            (NNFFormula.atom true
              (FormulaAtom.action (GActionPattern.K (GTermPattern.metaVar { val := 2 })) { val := 1 }))).and
        (NNFFormula.allM VarSort.msg { val := 3 }
          (NNFFormula.allT { val := 1 }
            ((NNFFormula.atom false
                  (FormulaAtom.action
                    (GActionPattern.ProtoAction Examples.Minimal.MinimalPSK.Action.Reveal
                      [GTermPattern.metaVar { val := 3 }])
                    { val := 1 })).or
              (NNFFormula.atom false
                (FormulaAtom.action
                  (GActionPattern.ProtoAction Examples.Minimal.MinimalPSK.Action.Honest
                    [GTermPattern.metaVar { val := 3 }])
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
    ``Tamalean.Core.Refutation.Seed.holdsNonRedundant_of_seedOf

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
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.metaVar { val := 5 }])
          { val := 0 })),
    Constraint.formula NNFFormula.ff]
The reflected seed:
  [Constraint.formula
      (NNFFormula.atom true
        (FormulaAtom.action (GActionPattern.ProtoAction SeedShapes.Action.A [GTermPattern.const ""]) { val := 0 })),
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
