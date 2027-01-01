module

public import Tamalean.Metatheory
public import Tamalean.Examples.Minimal.SpthyLemmas
public import Tamalean.Examples.Minimal.TacticShowcase
public import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.SpthyLemmas
meta import Tamalean.Examples.Minimal.TacticShowcase
meta import Tamalean.Test.Spthy.MinimalSpthy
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
import all Tamalean.Metatheory.Search.Driver
import all Tamalean.Metatheory.Search.EagerMoves
import all Tamalean.Metatheory.Search.EdgeMoves
import all Tamalean.Metatheory.Search.EquationMoves
import all Tamalean.Metatheory.Search.FormulaMoves
import all Tamalean.Metatheory.Search.FormulasHold
import all Tamalean.Metatheory.Search.FreshMoves
import all Tamalean.Metatheory.Search.GoalReader
import all Tamalean.Metatheory.Search.GraphProgress
import all Tamalean.Metatheory.Search.GuardsMatch
import all Tamalean.Metatheory.Search.GuardsObserved
import all Tamalean.Metatheory.Search.Invariant.BindersOccur
import all Tamalean.Metatheory.Search.Invariant.ChainStarts
import all Tamalean.Metatheory.Search.Invariant.ChainsAtKD
import all Tamalean.Metatheory.Search.Invariant.DecidedFormulas
import all Tamalean.Metatheory.Search.Invariant.Decompositions
import all Tamalean.Metatheory.Search.Invariant.EvalGuardSim
import all Tamalean.Metatheory.Search.Invariant.Followed
import all Tamalean.Metatheory.Search.Invariant.FormulaSim
import all Tamalean.Metatheory.Search.Invariant.GuardSim
import all Tamalean.Metatheory.Search.Invariant.GuardedUniversals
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
import all Tamalean.Examples.Minimal.CertifiedProofs
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.Minimal.Pattern
import all Tamalean.Examples.Minimal.Properties
import all Tamalean.Examples.Minimal.SpthyLemmas
import all Tamalean.Examples.Minimal.TacticShowcase
import all Tamalean.Test.Spthy.MinimalSpthy

/-!
# Formulas under a renaming of normal forms: examples

The side condition of the bridge from the textbook attacker, which applies destructors too
(`TraceFormula.stuckInvariantB`), and the invariance it gives (`TraceFormula.evalT_congr_renaming`).

* **Every lemma of MinimalPSK and of `minimal.spthy` meets the two conditions on terms**: its
  term patterns are constructor-only and it quantifies over no public names.  Those that are
  bridgeable meet the whole condition; the three lemmas about the attacker's construction
  knowledge mention `KU`, which no bridge takes.
* **A formula that fails a condition**: a destructor in a pattern, and a quantifier over public
  names.
* **The invariance on two traces of MinimalPSK's steps**: one reveals the stuck term
  `sdec('a', 'b')`, the other its stand-in `'s0'`, and a renaming that swaps the two relates their
  labels.  A formula that meets the condition has the same value on both; the two formulas that
  fail it tell them apart, so neither condition on terms can be dropped.

The lemma needs no valid trace, and these traces are not: they are lists of MinimalPSK's steps.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.RenamingInvariance

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal
  Tamalean.Examples.Minimal.MinimalPSK

open Lean Elab Term Meta in
/-- `formula_of% l`: the formula of the lemma `l`, a theorem or a statement that unfolds to
a lemma of a model (`model.Holds φ`, `model.Sat φ`; its formula numbered, by the model's
`numbering`), to `ModuloTheory.Holds registry φ` or `ModuloTheory.Sat registry φ` (over
`E`-classes, `TraceFormula.HoldsE` or `TraceFormula.SatE`), or to `TraceFormula.Holds registry φ`
or `TraceFormula.Sat registry φ`. -/
elab "formula_of% " l:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo l
  let ci ← getConstInfo n
  -- a module sees an imported theorem as an axiom: the kind it was declared with
  let mut e := if ci.isThm || wasOriginallyTheorem (← getEnv) n then ci.type else mkConst n (ci.levelParams.map mkLevelParam)
  for _ in [0:64] do
    if e.isAppOfArity ``Tamalean.Spec.TraceFormula.HoldsE 4 ||
        e.isAppOfArity ``Tamalean.Spec.TraceFormula.SatE 4 ||
        e.isAppOfArity ``Tamalean.Spec.TraceFormula.Holds 5 ||
        e.isAppOfArity ``Tamalean.Spec.TraceFormula.Sat 5 then
      return e.appArg!
    if e.isAppOfArity ``Tamalean.Spec.Model.Holds 3 ||
        e.isAppOfArity ``Tamalean.Spec.Model.Sat 3 then
      let env ← getEnv
      let some (.const m _) := (e.getArg! 1).find? fun
          | .const c _ => env.contains (c.getPrefix ++ `numbering)
          | _ => false
        | break
      return ← mkAppM ``Tamalean.Metatheory.SymbolRenaming.formula
        #[mkConst (m.getPrefix ++ `numbering), e.appArg!]
    match ← unfoldDefinition? e with
    | some e' => e := e'
    | none => break
  throwError "formula_of%: `{l}` is not a lemma over every trace or an exists-trace lemma"

/-! ## MinimalPSK's lemmas -/

example : (formula_of% CertifiedProofs.running_implies_fresh).stuckInvariantB = true := by decide
example : (formula_of% CertifiedProofs.register_fresh_unique).stuckInvariantB = true := by decide
example : (formula_of% CertifiedProofs.injective_agreement_A).stuckInvariantB = true := by decide
example : (formula_of% CertifiedProofs.noninjective_agreement_A).stuckInvariantB = true := by
  decide
example : (formula_of% CertifiedProofs.noninjective_agreement_B).stuckInvariantB = true := by
  decide
example : (formula_of% CertifiedProofs.running_implies_fresh_full).stuckInvariantB = true := by
  decide
example : (formula_of% CertifiedProofs.commit_injective_forall).stuckInvariantB = true := by
  decide
example : (formula_of% CertifiedProofs.running_before_commit).stuckInvariantB = true := by decide
example : (formula_of% CertifiedProofs.nonce_secrecy).stuckInvariantB = true := by decide
example : (formula_of% CertifiedProofs.nonce_secrecy_wo_honesty).stuckInvariantB = true := by
  decide
example : (formula_of% CertifiedProofs.executable).stuckInvariantB = true := by decide
example : (formula_of% TacticShowcase.nonce_secrecy_auto).stuckInvariantB = true := by decide
example : (formula_of% TacticShowcase.nonce_secrecy_guided).stuckInvariantB = true := by decide
example : (formula_of% TacticShowcase.injective_agreement_A_auto).stuckInvariantB = true := by
  decide
example : (formula_of% TacticShowcase.injective_agreement_A_guided).stuckInvariantB = true := by
  decide
example : (formula_of% SpthyLemmas.executable).stuckInvariantB = true := by decide
example : (formula_of% SpthyLemmas.nonce_secrecy).stuckInvariantB = true := by decide
example : (formula_of% SpthyLemmas.noninjective_agreement_A).stuckInvariantB = true := by decide
example : (formula_of% SpthyLemmas.noninjective_agreement_B).stuckInvariantB = true := by decide
example : (formula_of% SpthyLemmas.injective_agreement_A).stuckInvariantB = true := by decide
example : (formula_of% SpthyLemmas.runningImpliesFresh).stuckInvariantB = true := by decide

/-- The lemmas about the attacker's construction knowledge mention `KU`: they are not bridgeable,
and only that fails. -/
example : (formula_of% CertifiedProofs.first_message_payload).stuckInvariantB = false ∧
    (formula_of% CertifiedProofs.first_message_payload).mentionsKU = true ∧
    (formula_of% CertifiedProofs.first_message_payload).constructorOnly = true ∧
    (formula_of% CertifiedProofs.first_message_payload).quantifiesPub = false := by decide
example : (formula_of% CertifiedProofs.first_payload_pair).stuckInvariantB = false ∧
    (formula_of% CertifiedProofs.first_payload_pair).mentionsKU = true ∧
    (formula_of% CertifiedProofs.first_payload_pair).constructorOnly = true ∧
    (formula_of% CertifiedProofs.first_payload_pair).quantifiesPub = false := by decide
example : (formula_of% CertifiedProofs.reply_payload_pair).stuckInvariantB = false ∧
    (formula_of% CertifiedProofs.reply_payload_pair).mentionsKU = true ∧
    (formula_of% CertifiedProofs.reply_payload_pair).constructorOnly = true ∧
    (formula_of% CertifiedProofs.reply_payload_pair).quantifiesPub = false := by decide

/-! ## `minimal.spthy`'s lemmas, as the `.spthy` reader states them -/

section Spthy

open Tamalean.Test.Spthy.MinimalExample

example : (formula_of% Lemmas.executable).stuckInvariantB = true := by decide
example : (formula_of% Lemmas.runningImpliesFreshLemma).stuckInvariantB = true := by decide
example : (formula_of% Lemmas.nonce_secrecy).stuckInvariantB = true := by decide
example : (formula_of% Lemmas.noninjective_agreement_A).stuckInvariantB = true := by decide
example : (formula_of% Lemmas.noninjective_agreement_B).stuckInvariantB = true := by decide
example : (formula_of% Lemmas.injective_agreement_A).stuckInvariantB = true := by decide

end Spthy

/-! ## The traces: a stuck term and its stand-in -/

abbrev S := protocolSig

/-- The stuck term `sdec('a', 'b')`: `'a'` is no encryption under `'b'`. -/
private def stuck : Term := .func Fun.sdec [.const "a", .const "b"]
/-- Its stand-in, a public constant. -/
private def standIn : Term := .const "s0"

example : registry.theory.normTerm stuck = stuck := by decide

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- `Reveal(sdec('a', 'b')), Reveal('B')`. -/
private def withStuck : GDetailedTrace S :=
  [registry.stepOf revealPsk (vals [stuck, .const "B", .fresh 0])]
/-- `Reveal('s0'), Reveal('B')`. -/
private def withStandIn : GDetailedTrace S :=
  [registry.stepOf revealPsk (vals [standIn, .const "B", .fresh 0])]

/-! ## The renaming that swaps them -/

mutual

/-- Swap `sdec('a', 'b')` and `'s0'`, everywhere but under a destructor. -/
private def swap : Term → Term
  | .fresh n => .fresh n
  | .const c => if c = "s0" then stuck else .const c
  | .func f args =>
      if S.isDestructor f then
        if (GTerm.func f args : Term) = stuck then standIn else .func f args
      else .func f (swapList args)

private def swapList : List Term → List Term
  | [] => []
  | t :: ts => swap t :: swapList ts

end

private theorem swapList_eq (ts : List Term) : swapList ts = ts.map swap := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [swapList, ih]

private theorem swap_func_ctor {f : S.FunSym} (hf : S.isDestructor f = false) (args : List Term) :
    swap (.func f args) = .func f (args.map swap) := by
  simp [swap, hf, swapList_eq]

private theorem swap_func_dtor {f : S.FunSym} (hf : S.isDestructor f = true) (args : List Term) :
    swap (.func f args) = if (GTerm.func f args : Term) = stuck then standIn else .func f args := by
  simp [swap, hf]

private theorem swap_stuck : swap stuck = standIn := by decide
private theorem swap_standIn : swap standIn = stuck := by decide

private theorem swap_swap : ∀ t, swap (swap t) = t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const c =>
      by_cases hc : c = "s0"
      · subst hc; exact swap_standIn ▸ swap_stuck
      · simp [swap, hc]
  | func f args ih =>
      cases hf : S.isDestructor f with
      | true =>
          rw [swap_func_dtor hf]
          by_cases he : (GTerm.func f args : Term) = stuck
          · rw [ite_eq_left he, swap_standIn, he]
          · rw [ite_eq_right he, swap_func_dtor hf, ite_eq_right he]
      | false =>
          rw [swap_func_ctor hf, swap_func_ctor hf, List.map_map]
          congr 1
          conv_rhs => rw [← List.map_id args]
          exact List.map_congr_left fun a ha => ih a ha

private theorem structural : registry.theory.ConstructorStructural :=
  GTheory.constructorStructural_spec _ rfl

/-- The swap is a renaming of MinimalPSK's normal forms. -/
private def swapRenaming : NormalRenaming registry.theory :=
  NormalRenaming.ofStructural structural swap swap_swap (fun _ => rfl)
    (fun _ hf args => swap_func_ctor hf args)
    (fun t ht hnc => by
      cases t with
      | metaVar e => exact e.elim
      | fresh n => exact ht
      | const c =>
          by_cases hc : c = "s0"
          · subst hc
            show registry.theory.normTerm (swap standIn) = swap standIn
            rw [swap_standIn]
            decide
          · simpa [swap, hc] using ht
      | func f args =>
          rw [swap_func_dtor (hnc f args rfl)]
          by_cases he : (GTerm.func f args : Term) = stuck
          · rw [ite_eq_left he]; exact structural.const _
          · rw [ite_eq_right he]; exact ht)

/-- The two traces' labels correspond under the swap. -/
private theorem labels_renamed : withStandIn.kuFreeLabels =
    withStuck.kuFreeLabels.map (Multiset.map (GAction.mapTerms swapRenaming.ren)) := by
  decide

/-! ## A formula that meets the condition keeps its value -/

/-- Every revealed agent other than `B` is revealed together with `B`. -/
private def revealedWithB : TraceFormula S :=
  tamarinFormula All X #i. Reveal(X) @ #i ==> X = "B" | Reveal("B") @ #i

example : revealedWithB.stuckInvariantB = true := by decide
example : revealedWithB.neg.stuckInvariantB = true := by decide
example : revealedWithB.neg.stuckInvariantB = revealedWithB.stuckInvariantB :=
  TraceFormula.stuckInvariantB_neg revealedWithB

example (tv tv' : S.TermValuation) (iv iv' : TimeValuation) :
    revealedWithB.evalT registry.theory withStuck tv iv ↔
      revealedWithB.evalT registry.theory withStandIn tv' iv' :=
  TraceFormula.evalT_congr_renaming (by decide) swapRenaming (by decide) labels_renamed
    tv tv' iv iv'

/-! ## A destructor in a pattern -/

/-- `∃ #i. Reveal(sdec('a', 'b')) @ #i`. -/
private def revealsStuck : TraceFormula S :=
  .exT ⟨0⟩ (.action (.ProtoAction .Reveal [stuck.toPattern]) ⟨0⟩)

example : revealsStuck.stuckInvariantB = false := by decide
example : revealsStuck.bridgeableB = true ∧ revealsStuck.constructorOnly = false ∧
    revealsStuck.quantifiesPub = false := by decide

/-- It holds on the trace with the stuck term… -/
example : revealsStuck.evalT registry.theory withStuck (TraceFormula.dummyTV S)
    TraceFormula.dummyIV :=
  ⟨0, by simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx]; decide⟩

/-- …but not on the one with its stand-in. -/
example : ¬ revealsStuck.evalT registry.theory withStandIn (TraceFormula.dummyTV S)
    TraceFormula.dummyIV := by
  have hno : ∀ k < withStandIn.length, ∀ h : k < withStandIn.length,
      (GActionPattern.ProtoAction .Reveal [stuck.toPattern] : GActionPattern S).evalT
        registry.theory (TraceFormula.dummyTV S) ∉ withStandIn[k].label := by
    decide
  simp only [revealsStuck, TraceFormula.evalT, GDetailedTrace.actionAtIdx]
  rintro ⟨k, hk, hm⟩
  exact hno _ hk hk hm

/-! ## A quantifier over public names -/

/-- `∃ $X #i. Reveal(X) @ #i & not (X = 'B')`. -/
private def revealsPubOtherThanB : TraceFormula S :=
  .exM .pub ⟨0⟩ (.exT ⟨0⟩ (.and (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨0⟩)
    (.neg (.mEq (.metaVar ⟨0⟩) (.const "B")))))

example : revealsPubOtherThanB.stuckInvariantB = false := by decide
example : revealsPubOtherThanB.bridgeableB = true ∧
    revealsPubOtherThanB.constructorOnly = true ∧ revealsPubOtherThanB.quantifiesPub = true := by
  decide

/-- It holds on the trace with the stand-in, a public name… -/
example : revealsPubOtherThanB.evalT registry.theory withStandIn (TraceFormula.dummyTV S)
    TraceFormula.dummyIV := by
  refine ⟨standIn, show (registry.theory.normTerm standIn).IsConst by decide, 0, ?_⟩
  simp only [TraceFormula.evalT, GDetailedTrace.actionAtIdx]
  decide

/-- …but not on the one with the stuck term, which is no public name. -/
example : ¬ revealsPubOtherThanB.evalT registry.theory withStuck (TraceFormula.dummyTV S)
    TraceFormula.dummyIV := by
  have hlabel : ∀ k < withStuck.length, ∀ h : k < withStuck.length, withStuck[k].label =
      (([.ProtoAction .Reveal [stuck], .ProtoAction .Reveal [.const "B"]] :
        List (GAction S.toGActionSignature)) : ActionLabel S) := by
    decide
  simp only [revealsPubOtherThanB, TraceFormula.evalT, GDetailedTrace.actionAtIdx,
    TimeValuation.set, TermValuation.set, ↓reduceIte,
    GTermPattern.eval_metaVar, GTermPattern.eval_const]
  rintro ⟨t, hpub, k, ⟨hk, hm⟩, hne⟩
  rw [hlabel k hk hk] at hm
  simp only [GActionPattern.evalT, registry.theory.normAction_eq, GAction.eval,
    GTermPattern.eval_metaVar, TermValuation.set, ↓reduceIte,
    GAction.mapTerms, List.map_cons, List.map_nil, registry.theory.normTerm_idempotent,
    Multiset.mem_coe, List.mem_cons, GAction.ProtoAction.injEq, List.cons.injEq, and_true,
    true_and, List.not_mem_nil, or_false] at hm
  rcases hm with hm | hm
  · rw [hm] at hpub; exact hpub
  · exact hne (by unfold GTheory.TermEq; rw [registry.theory.normTerm_idempotent, hm]; decide)

/-! ## Axioms -/

/--
info: 'Tamalean.Spec.TraceFormula.evalT_congr_renaming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TraceFormula.evalT_congr_renaming

end Tamalean.Test.Semantics.RenamingInvariance
