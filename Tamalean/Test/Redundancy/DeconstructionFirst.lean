module

public import Tamalean.Test.Redundancy.Merges
public import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Test.Redundancy.Merges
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
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations
import all Tamalean.Test.Redundancy.Merges
import all Tamalean.Test.Redundancy.Pairing
import all Tamalean.Test.Reuse.Lemmas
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
# Deconstruction before construction end to end

Tamarin's normal dependency graphs order the attacker's knowledge of one message: a node
concluding `K↓(m)` comes before a node concluding `K↑(m)`, which is a `coerce` or the
construction of a pair (CSF'12, §V-C, N6); its simplifier adds the ordering
(`exploitUniqueMsgOrder`, `Theory/Constraint/Solver/Simplify.hs`).  Every generated model that
passes the package's requirements declares it among its built-in criteria, after the merges:
no step concludes `KD t` after a step concluding `KU t`, and a step concluding `KU t` after a
step concluding `KD t` is a `coerce` unless `t` is a pair.

What is checked here:

* the model's criteria and evidence, MinimalPSK's and a model's with a ground equation, and that
  a Diffie-Hellman model does not pass the requirements;
* the elimination on a concrete trace in which the attacker builds a ciphertext under a leaked
  key, has it echoed, receives it and decrypts it: the reception and the decryption are dropped,
  since the attacker built what they deconstruct; the result replays, has the same labels, and
  meets the criterion, where the input does not;
* the elimination on a concrete trace of a model with an equation whose right-hand side sits two
  levels below its carrier, `dec(enc(g(x), k), k) = x`: the attacker builds `enc(g(~s), 'k')`,
  has it echoed and decrypts the copy he receives; the decryption is *rebased* onto Tamarin's
  rule one level down, `kd_0_0_dec_enc`, from the `KD(g(~s))` he received before;
* the branches of `kdBeforeKu`, by `decide`, a context closed by it over non-redundant traces
  only, and the search's move, at a slot whose step is known too;
* one message under two patterns: a logged `KU(?2)` is ordered after `KD(senc(?0, ?1))` once the
  context has `?2 = senc(?0, ?1)`, by the checker and by the search, and not without the
  equation;
* a `KD` in a state gives the `coerce`, as Tamarin adds it: the checker refuses an ordering after
  `KD(?2)` in a state, since no step at the slot of the logged `KU(?2)` need take it (as recorded,
  after the definitions, and for a pair too), and for `KD(senc(?0, ?1))` adds the `coerce` there,
  whose premise is that `KD` in the state there;
* `KU(senc(m, k)) @ #i & Echoed(senc(m, k)) @ #j ==> #i < #j`, which Tamarin 1.10.0 verifies,
  proved by `certify` as an explicit statement over non-redundant traces, and false over every
  trace; what makes it true there is the merges, as in Tamarin's proof, since no lemma's truth
  depends on deconstruction before construction;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
  Tamalean.Examples.Minimal

namespace Tamalean.Test.Redundancy.DeconstructionFirst

-- The attacker learns a key, and an echo returns whatever he sends.
tamarin_theory BuildEcho
functions: senc/2, sdec/2
equations: sdec(senc(m, k), k) = m
rule Leak: [ Fr(~k) ] --[ Leak(~k) ]-> [ Out(~k) ]
rule Echo: [ In(x) ] --[ Echoed(x) ]-> [ Out(x) ]
end

-- An equation whose right-hand side sits two levels below its carrier, and an echo.
tamarin_theory DeepEcho
functions: g/1, enc/2, dec/2
equations: dec(enc(g(x), k), k) = x
rule Setup: [ Fr(~s) ] --[ Secret(~s) ]-> [ Out(g(~s)) ]
rule Echo: [ In(x) ] --> [ Out(x) ]
end

/-! ## The model's criteria -/

namespace Build

open BuildEcho

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model passes the requirements (the frontend decided them: the attacker's rules as the
only ones concluding knowledge, closed walks down every equation through symbols at which the
carrier is argument-wise, and the law of its structural carrier that no construction concludes
an application of another argument-wise symbol). -/
example : DeconstructionFirst.okB registry = true := registryDeconstructionFirst.ok

/-- So its criteria, the bundle, keep the traces of pairing, fresh names, the merges, and
deconstruction before construction (`Builtin.nonRedundant_iff_deductionOrderFresh_empty`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt ∧
        freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_deductionOrderFresh_empty (fun _ => rfl) rfl

/-- The checker's evidence enables the ordering. -/
example : ReductionEvidence.kdBeforeKu (R := criteria) = true := by decide

/-- The built-in criteria with the package, which a model that fails the bundle's checks keeps:
the elimination below is the package's own (`DeconstructionFirst.eliminate`). -/
abbrev builtin : RedundancyCriteria registry :=
  Builtin.criteria registry [registryPairingHead] (some registryFreshNames)
    (some registryDeconstructionFirst)

/-! ## The attacker builds a ciphertext and later receives it -/

def k : Term := .fresh 0
def a : Term := .fresh 1
def c : Term := .func .senc [a, k]

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- `Leak` sends `~k`; the attacker receives and coerces it, makes his own `~a`, builds
`senc(~a, ~k)` and sends it; the echo returns it; he receives it and decrypts it. -/
def built : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [k]),
   (Leak, vals [k]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k]),
   (AttackerRules.fr S, vals [a]),
   (AttackerRules.genFresh S, vals [a]),
   (AttackerRules.kuApply S .senc (by decide), vals [a, k]),
   (AttackerRules.isend S, vals [c]),
   (Echo, vals [c]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.kdApply S sdecAxiom, vals [a, k])]

def dt : GDetailedTrace S := registry.traceOf built

/-- The run is a run of the model… -/
example : (registry.replay built).isSome = true := by decide

/-- …that meets the merges and fresh names, but not the criterion: it receives `senc(~a, ~k)`
after building it. -/
example : MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt := by decide
example : ¬ DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt := by decide

/-- **The elimination drops the reception and the decryption** of the ciphertext the attacker
built… -/
example : (builtin.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "Leak", "irecv", "coerce", "fr", "gen_fresh", "ku_senc", "isend", "Echo"] := by
  decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (builtin.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (builtin.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and meet the criterion. -/
example : DeconstructionFirst (transparentTerm registry [registryPairingHead])
    (builtin.eliminate dt) := by decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (builtin.eliminate dt) ∧
    builtin.NonRedundant (builtin.eliminate dt) :=
  let ⟨hv, hn, _⟩ := builtin.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-- **The model's own criteria, the bundle, do the same with their elimination**: the result
replays, has the same labels once `KU` actions and silent steps are dropped, and meets the
criterion. -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

example : DeconstructionFirst (transparentTerm registry [registryPairingHead])
    (criteria.eliminate dt) := by decide

/-! ## The ordering in the checker -/

def cPat : S.GTermPattern := .func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- `KD(t)` in the state at `#s`: the premise of a `coerce` there. -/
def kdIn (t : S.GTermPattern) (s : Nat) : Constraint S :=
  .node ⟨s⟩ ⟨AttackerRules.coerce S, [t]⟩

/-- The attacker's construction of `senc(?0, ?1)`, a node. -/
def builtStep : Constraint S :=
  .node ⟨0⟩ (Node.ofSubst (AttackerRules.kuApply S .senc (by decide)) fun m => .metaVar m)

/-- A context in which the attacker logs `KU(senc(?0, ?1))` at `#0` by constructing it, while
`KD(senc(?0, ?1))` is in the state at `#1`. -/
def builtCtx : Ctx S :=
  [builtStep, Constraint.observed (.KU cPat) ⟨0⟩, kdIn cPat 1]

/-- **`kdBeforeKu`'s one branch**: the step at `#0` is a `coerce`, since `senc` is no transparent
head, whose premise is `KD(senc(?0, ?1))` in the state there. -/
example : checkReductionR registry criteria.checkerData builtCtx (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
    some [[.node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩] ++ builtCtx] := by
  decide

/-- The branch names two rules at `#0`, so the search over non-redundant traces closes it… -/
example : checkPlanR registry criteria.checkerData builtCtx
    (.reduce (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) []) = true := by
  decide

/-- …and the checker over every trace rejects the reduction. -/
example : checkReduction registry builtCtx (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) = none := by decide

theorem builtCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt builtCtx := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  -- the one case names two rules at `#0`, and is closed in Lean's context at once
  rstep (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩)

/-- **The search's ordering move**: with `KU(senc(?0, ?1))` logged at `#0` by no known step and
`KD(senc(?0, ?1))` in the state at `#1`, the search orders the two (and takes it first and alone,
as Tamarin's simplifier adds the ordering). -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData
    [Constraint.observed (.KU cPat) ⟨0⟩, kdIn cPat 1] with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- **It orders them at a slot whose step is known too**, as Tamarin orders every `KD`
conclusion before every `KU` action of one message: in `builtCtx` the step at `#0` is a
construction, and the move closes the branch (above). -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData builtCtx with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- Once the context has what the move adds, the `coerce` at `#0` and `KD(senc(?0, ?1))` in the
state there, there is no move. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData
    [.node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩,
      Constraint.observed (.KU cPat) ⟨0⟩, kdIn cPat 1]).isEmpty = true := by
  decide

/-! ## One message under two patterns

The checker keeps the equations of a context, so a context can log `KU(?2)` while it has
`KD(senc(?0, ?1))` in a state, with `?2 = senc(?0, ?1)` among its equations.  The ordering
compares the two after the context's definitions, as the merges do. -/

def w : S.GTermPattern := .metaVar ⟨2⟩

/-- `KU(?2)` logged at `#0` and `KD(senc(?0, ?1))` in the state at `#1`: two terms… -/
def orderTwoCtx : Ctx S :=
  [Constraint.observed (.KU w) ⟨0⟩, kdIn cPat 1]

/-- …and one, once the context has `?2 = senc(?0, ?1)`. -/
def orderDefCtx : Ctx S := Constraint.eqTerm w cPat :: orderTwoCtx

/-- **The ordering applies**, under the term both resolve to: the step at `#0` is a `coerce`, whose
premise is `KD(senc(?0, ?1))` in the state there. -/
example : checkReductionR registry criteria.checkerData orderDefCtx
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
      some [[.node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩] ++ orderDefCtx] := by
  decide

/-- Without the equation the two are of two terms, and the reduction is rejected. -/
example : checkReductionR registry criteria.checkerData orderTwoCtx
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) = none := by
  decide

/-- A conclusion `KD(?2)` of a node at `#1`, the receipt of `?2`, is read the same way, and gives
the order. -/
private def orderConclCtx : Ctx S :=
  [Constraint.eqTerm w cPat, Constraint.observed (.KU cPat) ⟨0⟩,
    .node ⟨1⟩ ⟨AttackerRules.irecv S, [w]⟩]

example : checkReductionR registry criteria.checkerData orderConclCtx
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
      some [[Constraint.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩] ++
        orderConclCtx] := by
  decide

/-- **The search's move**, with the term the logged `KU(?2)` resolves to… -/
example : (match Search.kdBeforeKuMoves registry criteria.checkerData orderDefCtx with
    | [.kdBeforeKu t i j] => t == cPat && i == ⟨1⟩ && j == ⟨0⟩
    | _ => false) = true := by
  decide

/-- …and none without the equation. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData orderTwoCtx).isEmpty = true := by
  decide

/-- With a construction at `#0` on top, the ordering closes the branch: no non-redundant trace
constructs a message it has by deconstruction. -/
theorem orderDefCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt
      (builtStep :: orderDefCtx) := by
  obtain ⟨htr, hfu⟩ := hv
  intro hreal; revert hreal
  rstep (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩)

/-! ## A `KD` in a state: the `coerce`

Tamarin solves a `KU` by `coerce` by adding the node `[KD(t)] --[KU(t)]-> [KU(t)]`, whose premise
`KD(t)` becomes a goal: it has no fact in a state that no step takes.  Nor has the checker: for a
`KD(t)` in a state before the logged `KU(t)` it adds the `coerce` at the slot of the `KU`, for a
term of one (an application of a head that is not transparent), and nothing else; the `coerce`'s
premise is `KD(t)` in the state there.  The step that logs the `KU` of a message variable, or of a
pair, need not be a `coerce`, so there the checker adds nothing. -/

/-- `KU(?2)` logged at `#0`, and `KD(?2)` in the state at `#1`. -/
private def varCtx : Ctx S := [Constraint.observed (.KU w) ⟨0⟩, kdIn w 1]

/-- **The checker refuses an ordering after a `KD(?2)` in a state**: no step at `#0` need take
it. -/
example : checkReductionR registry criteria.checkerData varCtx (.kdBeforeKu w ⟨1⟩ ⟨0⟩) =
    none := by
  decide

/-- Nor under a pattern that is `?2` after the context's definitions… -/
example : checkReductionR registry criteria.checkerData
    [Constraint.eqTerm w (.metaVar ⟨3⟩), Constraint.observed (.KU w) ⟨0⟩,
      kdIn (.metaVar ⟨3⟩) 1]
    (.kdBeforeKu (.metaVar ⟨3⟩) ⟨1⟩ ⟨0⟩) = none := by
  decide

/-- …or for a pair, a transparent application. -/
private def pairPat : S.GTermPattern := .func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

example : checkReductionR registry criteria.checkerData
    [Constraint.observed (.KU pairPat) ⟨0⟩, kdIn pairPat 1]
    (.kdBeforeKu pairPat ⟨1⟩ ⟨0⟩) = none := by
  decide

/-- **It adds the `coerce`**: for `senc(?0, ?1)`, the `coerce` at `#0`, whose premise is `KD` in
the state there. -/
example : checkReductionR registry criteria.checkerData
    [Constraint.observed (.KU cPat) ⟨0⟩, kdIn cPat 1]
    (.kdBeforeKu cPat ⟨1⟩ ⟨0⟩) =
      some [[.node ⟨0⟩ ⟨AttackerRules.coerce S, [cPat]⟩,
        Constraint.observed (.KU cPat) ⟨0⟩, kdIn cPat 1]] := by
  decide

/-- A `KD(?2)` that a step concludes still gives the order of the two steps, and nothing more. -/
example : checkReductionR registry criteria.checkerData
    [Constraint.observed (.KU w) ⟨0⟩, .node ⟨1⟩ ⟨AttackerRules.irecv S, [w]⟩]
    (.kdBeforeKu w ⟨1⟩ ⟨0⟩) =
    some [[Constraint.ltIdx ⟨1⟩ ⟨0⟩, Constraint.observed (.KU w) ⟨0⟩,
      .node ⟨1⟩ ⟨AttackerRules.irecv S, [w]⟩]] := by
  decide

/-- The search proposes no ordering for the `KD(?2)` in a state. -/
example : (Search.kdBeforeKuMoves registry criteria.checkerData varCtx).isEmpty = true := by
  decide

/-! ## A lemma on `KU`, in Tamarin's reading

No guarded lemma tells the traces the package keeps from the traces the earlier criteria keep:
its elimination keeps the label of every step it keeps, `KU` actions included, in order
(`mem_eliminate`, `eliminate_map_sublist`), and the steps it drops log nothing, so a guarded
formula has the same truth value on a trace and on its elimination (Tamarin's Lemma 19, on
removing empty steps; not stated here for formulas with `KU`).  What the package gives is the
checker's ordering, which the context above uses.  The lemma below is one this model's criteria
make true and every trace does not, through the merges: the attacker's one `KU` of a ciphertext
comes before the echo of it, as Tamarin proves it in its simplifier, where the `KU` of `isend`'s
premise is merged with the lemma's (N5↑). -/

/-- `KU(senc(m, k)) @ #i & Echoed(senc(m, k)) @ #j ==> #i < #j`: the attacker's one `KU` of an
echoed ciphertext comes before the echo. -/
abbrev kuBeforeEcho : TraceFormula S :=
  tamarinFormula All m k #i #j. KU(senc(m, k)) @ #i & Echoed(senc(m, k)) @ #j ==> #i < #j

/-- **Over non-redundant traces the `KU` of an echoed ciphertext comes before the echo**, as
Tamarin 1.10.0 verifies (`simplify`, then "by contradiction /* from formulas */"). -/
theorem ku_before_echo : ModuloTheory.HoldsNonRedundant registry kuBeforeEcho := by
  certify

/-- The search's plan, `solveAction [kuUnique]`: the echo's step consumed `In`, which `isend`
produced from the attacker's `KU`, logged before `isend` (the step's premises are exploited when
its node is added), and that `KU` is the lemma's, so the lemma's comes before the echo.
Tamarin's simplifier makes the same steps (the constraint rules DG2_2 for `In`, DG2_{2,u} for
the `KU` premise, and N5↑). -/
example : ModuloTheory.HoldsNonRedundant registry kuBeforeEcho := by
  refute_enter
  guard_plan_exactly "solveAction" "kuUnique"
  certify_leaf

/-- The attacker builds `senc(~a, ~k)`, has it echoed, receives it and coerces it: a second
`KU(senc(~a, ~k))`, after the echo. -/
private def again : List (GLawfulProtocolRule S × S.TermValuation) :=
  built.take 10 ++ [(AttackerRules.coerce S, vals [c])]

private def dtAgain : GDetailedTrace S := registry.traceOf again

private theorem dtAgain_valid : registry.ValidTrace dtAgain :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- **Over every trace the lemma is false**: the second `KU(senc(~a, ~k))`, at `#10`, comes after
the echo, at `#8`. -/
theorem ku_before_echo_fails : ¬ ModuloTheory.Holds registry kuBeforeEcho := by
  rw [ModuloTheory.holds_iff registry kuBeforeEcho]
  intro h
  have hφ := h dtAgain dtAgain_valid.1 dtAgain_valid.2
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx, TimeValuation.set] at hφ
  have := hφ a trivial k trivial 10 8 ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  simp at this

end Build

/-! ## A rebase onto the rule one level down -/

namespace Deep

open DeepEcho

abbrev S := protocolSig
abbrev Term := S.GTerm
/-- The built-in criteria with the package, which a model that fails the bundle's checks keeps:
the elimination below is the package's own (`DeconstructionFirst.eliminate`). -/
abbrev builtin : RedundancyCriteria registry :=
  Builtin.criteria registry [registryPairingHead] (some registryFreshNames)
    (some registryDeconstructionFirst)

/-- The model passes the requirements: the walk down `dec`'s equation reaches Tamarin's rule
below the root, `kd_0_0_dec_enc`. -/
example : DeconstructionFirst.okB registry = true := registryDeconstructionFirst.ok

def s : Term := .fresh 0
def kk : Term := .const "k"
def gs : Term := .func .g [s]
def e : Term := .func .enc [gs, kk]

def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- `kd_0_0_dec_enc`, the rule below the root of `dec`'s equation. -/
private def kdDecEnc : GLawfulProtocolRule S :=
  ⟨AttackerRules.kdRule S decAxiom.rule.rhs
      { name := "kd_0_0_dec_enc", carrier := .func .g [.metaVar ⟨0⟩],
        keys := [.metaVar ⟨1⟩, .metaVar ⟨1⟩] },
    .attacker, by decide⟩

/-- `Setup` sends `g(~s)`; the attacker receives and coerces it, builds `enc(g(~s), 'k')` and
sends it; the echo returns it; he receives it and decrypts it with `kd_dec`, then coerces and
sends `~s`. -/
def deep : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [s]),
   (Setup, vals [s]),
   (AttackerRules.irecv S, vals [gs]),
   (AttackerRules.coerce S, vals [gs]),
   (AttackerRules.pub S, vals [kk]),
   (AttackerRules.kuApply S .enc (by decide), vals [gs, kk]),
   (AttackerRules.isend S, vals [e]),
   (Echo, vals [e]),
   (AttackerRules.irecv S, vals [e]),
   (AttackerRules.kdApply S decAxiom, vals [s, kk]),
   (AttackerRules.coerce S, vals [s]),
   (AttackerRules.isend S, vals [s])]

def dt : GDetailedTrace S := registry.traceOf deep

example : (registry.replay deep).isSome = true := by decide

/-- **The decryption of the copy is rebased onto `kd_0_0_dec_enc`**, from the `KD(g(~s))` the
attacker received before he built the ciphertext; the reception of the copy is dropped. -/
example : (builtin.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "Setup", "irecv", "coerce", "pub", "ku_enc", "isend", "Echo", "kd_0_0_dec_enc",
      "coerce", "isend"] := by
  decide

example : (registry.replayFrom initialState (builtin.eliminate dt)).isSome = true := by decide

example : (builtin.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

example : DeconstructionFirst (transparentTerm registry [registryPairingHead])
    (builtin.eliminate dt) := by decide

/-- The model's own criteria, the bundle, with their elimination: the result replays, keeps the
labels, and meets the criterion. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

example : DeconstructionFirst (transparentTerm registry [registryPairingHead])
    (criteria.eliminate dt) := by decide

end Deep

/-! ## Which models get the package -/

/-- MinimalPSK does. -/
example : DeconstructionFirst.okB MinimalPSK.registry = true := by decide +kernel

/-- A Diffie-Hellman model does not: its theory deconstruction (`d_exp`) concludes no subterm of
its `KD` premise.  With normal deduction it has the criterion with another elimination
(`Test/Redundancy/DeductionOrder.lean`). -/
example : DeconstructionFirst.okB Tamalean.Test.Frontend.Builtins.FbDHG.registry = false := by decide +kernel

/-- A model with a ground equation does, on its registry as on its `baseRegistry`: the ground
layer brings no argument-wise head to the root (`RTheory.withGround_keepsArgwiseRoots`), and its
walks descend through argument-wise symbols only. -/
example : DeconstructionFirst.okB Tamalean.Test.Frontend.GroundEquations.GrPair.registry = true := by decide +kernel
example : DeconstructionFirst.okB Tamalean.Test.Frontend.GroundEquations.GrPair.baseRegistry = true := by decide +kernel

/-! ## Axioms -/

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

run_meta do
  let consts ← proofConstants ``Build.ku_before_echo
  -- the frontend registers the model's source table as its graph sources
  unless consts.contains ``checkLeafPlan_sound_graph do
    throwError "the proof of ku_before_echo does not mention checkLeafPlan_sound_graph"

-- Lean's axioms only.
run_meta do
  for thm in [``Build.ku_before_echo, ``Build.ku_before_echo_fails, ``Build.eliminate_dt,
      ``Build.builtCtx_not_realized, ``Build.orderDefCtx_not_realized,
      ``Tamalean.Core.Refutation.Checker.holdsKDAfter_sound,
      ``Tamalean.Core.Refutation.Checker.kdBeforeKu_key,
      ``Tamalean.Core.Refutation.Checker.kdBeforeKu_concluded,
      ``Tamalean.Core.Refutation.Checker.kdBeforeKu_inState,
      ``Tamalean.Core.DeconstructionFirst.eliminate_valid,
      ``Tamalean.Core.DeconstructionFirst.eliminate_criterion,
      ``Tamalean.Core.DeconstructionFirst.kuFreeLabels_eliminate,
      ``Tamalean.Core.DeconstructionFirst.eliminate_map_sublist,
      ``Tamalean.Core.DeconstructionFirst.mem_eliminate,
      ``Tamalean.Core.DeconstructionFirst.args_known,
      ``Tamalean.Core.DeconstructionFirst.rebaseWalk_spec,
      ``Tamalean.Core.DeconstructionFirst.dropKDAfterKU_valid,
      ``Tamalean.Core.DeconstructionFirst.kdBeforeKu_of_deconstructionFirst,
      ``Tamalean.Core.GSteps.rewrite_withPrefix,
      ``Tamalean.Core.Builtin.kdBeforeKu, ``Tamalean.Core.Builtin.evidence_sound,
      ``Tamalean.Core.Builtin.nonRedundant_iff_order,
      ``Tamalean.Core.Refutation.Checker.checkKdBeforeKuReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_step] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms Build.ku_before_echo
#print axioms Tamalean.Core.DeconstructionFirst.eliminate_valid
#print axioms Tamalean.Core.DeconstructionFirst.rebaseWalk_spec
#print axioms Tamalean.Core.Refutation.Checker.checkKdBeforeKuReduction_sound

end Tamalean.Test.Redundancy.DeconstructionFirst
