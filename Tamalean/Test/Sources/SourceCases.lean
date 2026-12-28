module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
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

/-!
# Source tables: a hand-written entry, its cases at a use, and the covering theorem

On `chain_wrapped.spthy`, a model without an equational builtin, the entry of the bare goal
`KU(senc(?0, ?1))` logged at `#0`, with a plan written by hand: `solveAction` on the goal, and
`solvePremise` on the `KD` premise of its `coerce` case, which leaves the receiving step and the
chain from it.  The plan checker returns four leaves: the `coerce` case with its chain, the
cases of `pub` and `gen_fresh`, which are contradictory, and the construction by `ku_senc`.

* **The certificate** (`SourceEntry.CheckedOn`): the kernel evaluates the plan checker on the
  goal and compares its leaves with the entry's; the two closed leaves are closed in Lean's
  context by the checker's closers (`rclose`), as the leaves of any plan.  With the model's
  criteria, and with the data of no criteria.
* **A case at a use**: in a context with `KU(senc(?3, ?4)) @ #2`, whose supply is `?5`, `#3`,
  the goal's `?0`, `?1`, `#0` become `?3`, `?4`, `#2`, and the local names move above the
  supply: the receiving step is at `#3` and receives `?5`.  The case keeps its nodes, and its
  chain is a `chain` constraint of the using context.
* **The covering theorem instantiated** (`SourceEntry.covers`, `SourceEntry.covers_all`): the
  using context, realized on a valid trace, has one of the two cases realized; over the traces
  the criteria keep, and over every trace.
* **The guard**: the entry of a fresh name declines where no honest step of the context takes
  `Fr` of the query, and applies where one does.
* **The table in a plan**, its entries as graph sources (`SourceEntry.graphSources`), as a model's
  table reaches the checker: `solveAction` takes the entry's cases, and the rules' where no entry
  applies; the refutation through `checkLeafPlan_sound_graph` with the entries' certificates; and
  `certify` with the table registered behind the model's own.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Sources.SourceCases

tamarin_theory_file "../Spthy/spthy/chain_wrapped.spthy"

namespace ChainWrapped

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
abbrev DAll : CriteriaData S :=
  (RedundancyCriteria.none (registry := registry)).checkerData
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
def sencP (m k : S.GTermPattern) : S.GTermPattern := .func Fun.senc [m, k]

/-- A context, printed. -/
private def render (ctx : Ctx S) : List String :=
  ctx.map (Search.constraintText Graph.Printer.plain)

/-! ## The entry -/

/-- The bare goal: `KU(senc(?0, ?1))` logged at `#0`. -/
def goal : Ctx S := [Constraint.observed (.KU (sencP (mv 0) (mv 1))) ⟨0⟩]

/-- The plan, by hand: the rules that log the goal, and under `coerce` the step that receives a
message with the chain from it. -/
def plan : LeafPlan S :=
  .reduce (.solveAction ⟨0⟩ (.KU (sencP (mv 0) (mv 1))))
    [.reduce (.solvePremise ⟨0⟩ 0) [.leaf .lean], .leaf .lean, .leaf .lean, .leaf .lean]

/-- The leaves the plan checker returns, with the criteria's data. -/
def leaves : List (Ctx S) := (checkLeafPlan registry D goal plan).getD []

/-- **The entry**: the cases of `pub` and `gen_fresh` are closed. -/
def entry : SourceEntry S := { goal, plan, leaves := leaves.zip [false, true, true, false] }

-- The plan checker returns the entry's leaves: what the kernel evaluates once per entry.
example : entry.checks registry D = true := by decide +kernel

#guard entry.cases.map render ==
  [["the step irecv(?2) at #1", "the chain from conclusion 0 at #1 to premise 0 at #0",
      "the step coerce(senc(?0, ?1)) at #0", "KU(senc(?0, ?1)) @ #0", "KU(senc(?0, ?1)) @ #0"],
    ["the step ku_senc(?0, ?1) at #0", "KU(senc(?0, ?1)) @ #0", "KU(?0) @ #1", "#1 < #0",
      "KU(?1) @ #3", "#3 < #0", "KU(senc(?0, ?1)) @ #0"]]

#guard entry.closed.map render ==
  [["the step pub(?2) at #0", "isConst(?2)", "KU(?2) @ #0", "?2 = senc(?0, ?1)",
      "KU(senc(?0, ?1)) @ #0"],
    ["the step gen_fresh(senc(?0, ?1)) at #0", "KU(senc(?0, ?1)) @ #0",
      "the step fr(senc(?0, ?1)) at #1", "isFresh(senc(?0, ?1))",
      "FreshBuiltin(senc(?0, ?1)) @ #1", "the edge from conclusion 0 at #1 to premise 0 at #0",
      "KU(senc(?0, ?1)) @ #0"]]

/-! ## The closed leaves, in Lean's context, by the closers -/

/-- A public constant is no encryption. -/
theorem pub_closed (dt : GDetailedTrace S) (_htr : registry.DetailedTraces dt) :
    CtxRealized registry dt leaves[1]! → False := by
  rclose

/-- A fresh name is no encryption. -/
theorem genFresh_closed (dt : GDetailedTrace S) (_htr : registry.DetailedTraces dt) :
    CtxRealized registry dt leaves[2]! → False := by
  rclose

/-- The closed leaves are contradictory on every valid trace. -/
theorem closed_leaves : ∀ l ∈ entry.closed, ∀ {dt : GDetailedTrace S},
    registry.DetailedTraces dt → CtxRealized registry dt l → False := by
  intro l hl dt htr
  have h : entry.closed = [leaves[1]!, leaves[2]!] := by decide +kernel
  rw [h] at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact pub_closed dt htr
  · rw [List.mem_singleton.mp hl]
    exact genFresh_closed dt htr

/-- **The entry's certificate over the traces the criteria keep.** -/
theorem entry_checked : entry.CheckedOn registry D criteria.NonRedundant where
  checks := by decide +kernel
  closed := fun l hl _ hv _ => closed_leaves l hl hv.1

/-! ## A case at a use -/

/-- A using context: the goal's action at other names, `KU(senc(?3, ?4)) @ #2`, and one more
constraint.  Its supply is `?5`, `#3`. -/
def useCtx : Ctx S :=
  [Constraint.observed (.KU (sencP (mv 3) (mv 4))) ⟨2⟩, Constraint.observed (.KU (mv 3)) ⟨1⟩]

example : Supply.ofCtx useCtx = ⟨5, 3⟩ := by decide +kernel

/-- The use: `?0 ↦ ?3`, `?1 ↦ ?4`, `#0 ↦ #2`. -/
def use : EntryUse S := ⟨[(⟨1⟩, mv 4), (⟨0⟩, mv 3)], [(⟨0⟩, ⟨2⟩)]⟩

-- It is the match of the goal's action against the context's.
#guard (entry.useAt? (.KU (sencP (mv 3) (mv 4))) ⟨2⟩).map (fun u => (u.terms, u.slots)) ==
  some (use.terms, use.slots)

/-- **The entry's cases at the use.** -/
def useCases : List (Supply × Ctx S) :=
  (entry.casesAt? registry (Supply.ofCtx useCtx) useCtx use).getD []

-- The entry applies there, by the kernel's evaluation.
example : entry.casesAt? registry (Supply.ofCtx useCtx) useCtx use = some useCases := by
  decide +kernel

-- The goal's names are the use's, the local ones are above the supply, and the goal's own
-- action is not added again.
#guard useCases.map (fun c => (c.1, render c.2)) ==
  [(⟨8, 4⟩, ["the step irecv(?7) at #3", "the chain from conclusion 0 at #3 to premise 0 at #2",
      "the step coerce(senc(?3, ?4)) at #2", "KU(senc(?3, ?4)) @ #2", "KU(?3) @ #1"]),
    (⟨5, 6⟩, ["the step ku_senc(?3, ?4) at #2", "KU(?3) @ #3", "#3 < #2", "KU(?4) @ #5",
      "#5 < #2", "KU(senc(?3, ?4)) @ #2", "KU(?3) @ #1"])]

-- **A case's chain is a chain of the using context**, between the renamed positions, and its
-- steps are nodes.
example : useCases.head?.map (fun c => decide (Constraint.chain ⟨3⟩ 0 ⟨2⟩ 0 ∈ c.2)) =
    some true := by decide +kernel
example : useCases.map (fun c => (c.2.filter Constraint.isNode).length) = [2, 1] := by
  decide +kernel

-- A table gives the cases of its first entry that applies, and none for a goal no entry has.
example : tableCasesAt? registry [entry] (Supply.ofCtx useCtx) useCtx ⟨2⟩
    (.KU (sencP (mv 3) (mv 4))) = some useCases := by decide +kernel
example : tableCasesAt? registry [entry] (Supply.ofCtx useCtx) useCtx ⟨1⟩
    (.KU (mv 3)) = none := by decide +kernel

-- The entry declines where its goal does not occur, and where the use is not below the supply.
example : entry.casesAt? registry (Supply.ofCtx useCtx) useCtx
    ⟨[(⟨1⟩, mv 4), (⟨0⟩, mv 3)], [(⟨0⟩, ⟨1⟩)]⟩ = none := by decide +kernel
example : entry.casesAt? registry ⟨4, 3⟩ useCtx use = none := by decide +kernel

/-! ## The covering theorem, instantiated -/

/-- **Over the traces the criteria keep**: where the using context is realized, one of the two
cases at the use is. -/
theorem useCtx_covered {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) (hreal : CtxRealized registry dt useCtx) :
    ∃ c ∈ useCases, CtxRealized registry dt c.2 :=
  SourceEntry.covers_realized registry criteria entry_checked hv hn
    (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) hreal

/-- The same in the extending form: a case holds under valuations that agree with the using
context's below its supply. -/
theorem useCtx_extends {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ useCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ useCases, CaseExtends registry dt π (Supply.ofCtx useCtx) tv iv c :=
  SourceEntry.covers registry criteria entry_checked hv hn hπ
    (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) henv

/-! ## Over every trace: the same entry, checked with the data of no criteria -/

-- The plan checker returns the same leaves with the data of no criteria.
example : checkLeafPlan registry DAll goal plan = some leaves := by decide +kernel

/-- **The entry's certificate over every trace.** -/
theorem entry_checked_all : entry.CheckedOn registry DAll fun _ => True where
  checks := by decide +kernel
  closed := fun l hl _ hv _ => closed_leaves l hl hv.1

/-- **Over every trace**: the using context has a case in the extending form. -/
theorem useCtx_extends_all {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ useCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ useCases, CaseExtends registry dt π (Supply.ofCtx useCtx) tv iv c :=
  SourceEntry.covers_all registry entry_checked_all hv hπ
    (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) henv

/-! ## The guard of a fresh name's entry -/

/-- The entry of a fresh name `KU(?0)`, `isFresh ?0`, with the plan that is one leaf: its one
case is the goal.  It has the guard of the atomic source. -/
def freshEntry : SourceEntry S :=
  { goal := [Constraint.observed (.KU (mv 0)) ⟨0⟩, .termCondition (.isFresh (mv 0))]
    plan := .leaf .lean
    leaves := [([Constraint.observed (.KU (mv 0)) ⟨0⟩, .termCondition (.isFresh (mv 0))], false)]
    guard := honestFreshGuard (mv 0) }

example : freshEntry.checks registry D = true := by decide +kernel

/-- A context with the goal and no honest step: the name's `KU`, and the name fresh. -/
def noStep : Ctx S :=
  [Constraint.observed (.KU (mv 2)) ⟨1⟩, .termCondition (.isFresh (mv 2))]

/-- The same with the step of `Sec` that takes `Fr` of the name: `Secret(?2) @ #0` solved. -/
def withStep : Ctx S :=
  ((checkReductionR registry D
    (Constraint.observed (.ProtoAction .Secret [mv 2]) ⟨0⟩ :: noStep)
    (.solveAction ⟨0⟩ (.ProtoAction .Secret [mv 2]))).getD []).headD []

#guard render withStep ==
  ["the step Sec(?2) at #0", "isFresh(?2)", "Secret(?2) @ #0", "the step fr(?2) at #2",
    "isFresh(?2)", "FreshBuiltin(?2) @ #2", "the edge from conclusion 0 at #2 to premise 0 at #0",
    "Secret(?2) @ #0", "KU(?2) @ #1", "isFresh(?2)"]

-- **Without an honest step that takes `Fr` of the query the entry declines**, although its goal
-- occurs; with the step it applies.
example : (freshEntry.useAt? (.KU (mv 2)) ⟨1⟩).bind
    (freshEntry.casesAt? registry (Supply.ofCtx noStep) noStep) = none := by
  decide +kernel
example : ((freshEntry.useAt? (.KU (mv 2)) ⟨1⟩).bind
    (freshEntry.casesAt? registry (Supply.ofCtx withStep) withStep)).isSome = true := by
  decide +kernel

/-! ## A fresh name's goal found as a sort condition -/

/-- `withStep` without its sort conditions: nothing says that `?2` is fresh but the step of
`Sec`, which consumes `Fr(?2)`.  No reduction builds such a context: the step's `fr` node brings
the sort condition with it. -/
def withStepNoSort : Ctx S :=
  withStep.filter (· != .termCondition (.isFresh (mv 2)))

#guard render withStepNoSort ==
  ["the step Sec(?2) at #0", "Secret(?2) @ #0", "the step fr(?2) at #2",
    "FreshBuiltin(?2) @ #2", "the edge from conclusion 0 at #2 to premise 0 at #0",
    "Secret(?2) @ #0", "KU(?2) @ #1"]

-- **The goal `isFresh ?0` is found only as a sort condition** (`Constraint.foundIn`), not
-- through the consumed `Fr`: without it the entry declines, although an honest step takes `Fr`
-- of the query.
example : (freshEntry.useAt? (.KU (mv 2)) ⟨1⟩).bind
    (freshEntry.casesAt? registry (Supply.ofCtx withStepNoSort) withStepNoSort) = none := by
  decide +kernel

/-- The fresh name's entry, certified: its one leaf is its case. -/
theorem freshEntry_checked : freshEntry.CheckedOn registry D criteria.NonRedundant where
  checks := by decide +kernel
  closed := fun l hl => by simp [freshEntry, SourceEntry.closed] at hl

/-- **The covering theorem at the fresh name's entry**: where `withStep` is realized, so is the
fresh name's case at it. -/
theorem withStep_covered {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) (hreal : CtxRealized registry dt withStep) :
    ∃ c ∈ ((freshEntry.useAt? (.KU (mv 2)) ⟨1⟩).bind
      (freshEntry.casesAt? registry (Supply.ofCtx withStep) withStep)).getD [],
      CtxRealized registry dt c.2 :=
  SourceEntry.covers_realized registry criteria freshEntry_checked hv hn
    (Supply.ofCtx_bounds withStep) (u := ⟨[(⟨0⟩, mv 2)], [(⟨0⟩, ⟨1⟩)]⟩)
    (by decide +kernel) hreal

/-! ## The table in a checked plan -/

/-- The table: the entry of `KU(senc(?0, ?1))`. -/
def table : List (SourceEntry S) := [entry]

/-- The table's certificate, over the traces the criteria keep. -/
theorem table_checked : ∀ e ∈ table, e.CheckedOn registry D criteria.NonRedundant := by
  intro e he
  rw [table, List.mem_singleton] at he
  exact he ▸ entry_checked

/-- The table's entries as graph sources (`SourceEntry.graphSources`), as a model's table reaches
the checker. -/
abbrev tableSources : List (GraphSource S) := SourceEntry.graphSources table

/-- The plan on the using context: `solveAction` on `KU(senc(?3, ?4)) @ #2`, a leaf per case. -/
def usePlan : LeafPlan S :=
  .reduce (.solveAction ⟨2⟩ (.KU (sencP (mv 3) (mv 4)))) [.leaf .lean, .leaf .lean]

/-- The goal at the slot without a node, `solveAction` on `KU(senc(?3, ?4)) @ #2`. -/
private def solveSenc : Reduction S := .solveAction ⟨2⟩ (.KU (sencP (mv 3) (mv 4)))

-- **With the table's graph sources, `solveAction` takes the entry's cases**: the two cases at the
-- use, where the rules give four (`coerce`, `pub`, `gen_fresh`, `ku_senc`).
example : checkLeafPlan registry (D.withGraphSources tableSources) useCtx usePlan =
    some (useCases.map (·.2)) := by
  decide +kernel
#guard (checkReductionR registry D useCtx solveSenc).map List.length == some 4

-- **The fall-back**: where no entry applies, the rules' cases, as without the table.  At
-- `KU(?3) @ #1`, which no entry's goal matches:
example : checkReductionG registry (D.withGraphSources tableSources) useCtx
      (.solveAction ⟨1⟩ (.KU (mv 3))) =
    checkReductionR registry D useCtx (.solveAction ⟨1⟩ (.KU (mv 3))) := by
  decide +kernel
-- and at a slot with a node, `#2` in the entry's first case, where `coerce` logs the goal:
example : checkReductionG registry (D.withGraphSources tableSources) (useCases.headD default).2
      solveSenc =
    checkReductionR registry D (useCases.headD default).2 solveSenc := by
  decide +kernel

/-- **The table in a proof**: the using context is refuted where both cases at the use are, by
the plan that reads the table's graph sources, through `checkLeafPlan_sound_graph` and their
certificate from the entries' (`SourceEntry.graphSourcesExtendOn`). -/
theorem useCtx_by_table {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt)
    (hcases : ∀ c ∈ useCases, CtxRealized registry dt c.2 → False) :
    CtxRealized registry dt useCtx → False :=
  checkLeafPlan_sound_graph registry criteria tableSources
    (SourceEntry.graphSourcesExtendOn registry criteria table_checked) hv hn
    usePlan useCtx (useCases.map (·.2)) (by decide +kernel) fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact hcases c hc

/-- **Over every trace**: the same, with the data of no criteria and the table certified over
every trace (`checkLeafPlan_sound_all_graph`, `SourceEntry.graphSourcesExtendOn_all`). -/
theorem useCtx_by_table_all {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hcases : ∀ c ∈ useCases, CtxRealized registry dt c.2 → False) :
    CtxRealized registry dt useCtx → False :=
  checkLeafPlan_sound_all_graph registry tableSources
    (SourceEntry.graphSourcesExtendOn_all registry fun e he => by
      rw [table, List.mem_singleton] at he
      exact he ▸ entry_checked_all)
    hv usePlan useCtx (useCases.map (·.2)) (by decide +kernel) fun l hl => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact hcases c hc

/-! ## `certify`, handed the table -/

section Tactic

/-- The table's graph sources behind the model's own (its source table, which the frontend
registers), under the model's criteria, with their certificate. -/
local instance (priority := high) withTable : DefaultGraphSourcesUnderCriteria registry :=
  ⟨SourceEntry.graphSources registry_sourceTable ++ tableSources⟩
local instance withTableCertified : CertifiedGraphSourcesOn registry criteria.NonRedundant
    (SourceEntry.graphSources registry_sourceTable ++ tableSources) :=
  ⟨GraphSource.extendsOn_append
    (SourceEntry.graphSourcesExtendOn registry criteria registry_sourceTable.checked)
    (SourceEntry.graphSourcesExtendOn registry criteria table_checked)⟩

set_option tamalean.certifyStats true in
/--
info: certify: plan of 6 nodes, 2 leaves, all by a reflected closer: freshTwiceClash ×2, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, openExistsAction 1; 0 substitute steps right after a source case or table entry; 2 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **`certify` with the table**: this table has no entry for a fresh name.  The search reads the
model's own source table first, whose entry for a fresh name solves the attacker's `KU(~s)`
(`solveAction`): the plan is that of `secret_certified` (`Test/Checker/Chains.lean`), and the
proof cites the certificate of this table's graph sources, behind the model's. -/
theorem secret_with_table : Lemmas.secret := by
  certify

/--
info: true
-/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let some (.thmInfo i) := (← Lean.getEnv).find? ``secret_with_table | return false
  return i.value.getUsedConstants.contains ``withTableCertified

end Tactic

end ChainWrapped

/-! ## Axioms -/

/--
info: 'Tamalean.Engine.Refutation.Checker.SourceEntry.covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SourceEntry.covers

/--
info: 'Tamalean.Engine.Refutation.Checker.SourceEntry.covers_all' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SourceEntry.covers_all

/--
info: 'Tamalean.Metatheory.Refutation.Checker.tableCasesAt?_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tableCasesAt?_covers

/--
info: 'Tamalean.Metatheory.consumed_Fr_isFresh' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms consumed_Fr_isFresh

/--
info: 'Tamalean.Test.Sources.SourceCases.ChainWrapped.useCtx_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChainWrapped.useCtx_covered

/--
info: 'Tamalean.Test.Sources.SourceCases.ChainWrapped.useCtx_extends_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ChainWrapped.useCtx_extends_all

end Tamalean.Test.Sources.SourceCases
