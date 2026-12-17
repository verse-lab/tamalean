module

public import Tamalean.Metatheory.Search.Completeness
public import Tamalean.Metatheory.Search.InductionStepSound
import Tamalean.Metatheory.Search.GuardedSeed
public import Tamalean.Metatheory.Normalized.WitnessSound
import Tamalean.Metatheory.Proof.Checker.RedundancyPrefixClosed
import Tamalean.Metatheory.Textbook.DestructorConstructions.Bridge

/-!
# The completeness statement for a lemma proved by induction

`certify by_induction` proves a lemma `φ` under restrictions `Rs` by Tamarin's induction: it runs
`certify`'s search on each step case of the lemma (`Induction.stepCases`), with the reused lemmas
seeded in front of it (`Induction.certifyCase`), in normal form (`Ctx.toNormal`).  A step case is
a context like the seed of a
lemma, with a last position (`Constraint.last`), which the scope admits (`SeedScope.formulas`).
So the statements about `certify` from a seed apply to each step case of the scope as they are
(`certifyData_never_stuck`), and their answers transfer to `φ` (`certify_never_stuck_cases`):
plans for all the step cases prove `φ` under `Rs` over the traces criteria keep that keep the
prefixes of the traces they keep (`Induction.holdsNonRedundant_of_stepCases`), and the trace of
an attack the search reports for a step case violates `φ` under `Rs`, since the kernel's check
of the trace is against that lemma.  The scope is asked of each step case (`CasesScope`), whose
conditions the kernel decides on the lemma.  The criteria must keep the prefixes of the traces
they keep (`RedundancyCriteria.PrefixClosed`), as the induction does: every package of criteria the
tactics build does.

On the data `certify` builds for a model (`builtinData`), whose criteria keep prefixes, in any order
of the moves and with each step case's induction hypotheses marked, plans for every step case prove
the lemma as the `.spthy` file states it, against the textbook attacker on every trace the
restrictions admit (`certify_proves_lemma_cases`), as `certify_proves_lemma` says of `certify`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Witness Tamalean.Engine.Witness Tamalean.Metatheory.Refutation.Induction
  Tamalean.Engine.Refutation.Induction Tamalean.Metatheory.Refutation.Seed
  Tamalean.Engine.Refutation.Seed

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The scope of the statement about a lemma proved by Tamarin's induction**: a model
(`ModelScope`) whose search runs with the built-in criteria (`CriteriaScope`), with its carrier's
certificate (`CarrierCertificate`), and a lemma
`φ` under the restrictions `Rs`, with reused lemmas `lemmas`, each condition a Boolean the kernel
evaluates:
* the induction takes the lemma (`Induction.casesReady`): the lemma and its restrictions are
  closed, each conjunct holds on the empty trace under the restrictions that may fail on a prefix
  (the base case, `Induction.holdsOnEmpty`), and every existential time point of a hypothesis is
  guarded;
* the context `certify` searches from for each step case (`Induction.certifyCase`: the step case,
  with the reused lemmas seeded, in normal form, `Ctx.toNormal`) passes the checks of the seed's
  part of the scope (`Ctx.seedScopeB`, `SeedScope`), a last position next to its formulas;
* the witness evaluator decides the negation of the lemma under its restrictions
  (`TraceEval.decidesB`). -/
structure CasesScope (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig)
    (lemmas : List (ReusableLemma registry)) (heads : List (TransparentHead registry))
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) : Prop where
  model : ModelScope registry D
  /-- The carrier's certificate (`CarrierCertificate`): on a structural carrier from the proofs
  (`CarrierCertificate.of_structural`), on every other carrier modulo its gaps. -/
  carrier : CarrierCertificate registry
  criteria : CriteriaScope registry D heads R F
  ready : casesReady Rs φ = true
  cases : ∀ ctx ∈ stepCases Rs φ,
    ((certifyCase ctx lemmas).toNormal registry.theory).seedScopeB registry.theory = true
  negationDecided : TraceEval.decidesB registry.theory ((φ.restricted Rs).toNNF false) = true

/-- A step case of a lemma of the scope gives a seed of the scope. -/
theorem CasesScope.scope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : CasesScope registry D Rs φ lemmas heads R F) {ctx : Ctx Sig}
    (hctx : ctx ∈ stepCases Rs φ) :
    Scope registry D ((certifyCase ctx lemmas).toNormal registry.theory) heads R F :=
  { model := S.model, seed := SeedScope.of_seedScopeB (S.cases ctx hctx), criteria := S.criteria }

/-- **A lemma of the scope stays in it with the search's heuristic and induction hypotheses**,
which no condition of the scope reads (`ModelScope.withSearch`, `CriteriaScope.withSearch`). -/
theorem CasesScope.withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    {h : Heuristic Sig} {H : List (NNFFormula Sig)}
    (S : CasesScope registry D Rs φ lemmas heads R F) :
    CasesScope registry ((D.withHeuristic h).withHypotheses H) Rs φ lemmas heads R F where
  model := S.model.withSearch
  carrier := S.carrier
  criteria := S.criteria.withSearch
  ready := S.ready
  cases := S.cases
  negationDecided := S.negationDecided

/-- **A trace that realizes a step case realizes the context `certify` searches from for it**,
where the reused lemmas hold on every valid trace: the lemmas seeded in front of the step case are
reused lemmas with their variables moved up (`Seed.seedLemmas_eq`), which a closed lemma does not
notice (`NNFFormula.evalT_shift_closed`), and a realized context realizes its normal form
(`CtxRealized.toNormal`). -/
theorem realized_certifyCase {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {lemmas : List (ReusableLemma registry)} (hL : ∀ L ∈ lemmas, L.Holds)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (h : CtxRealized registry dt ctx) :
    CtxRealized registry dt ((certifyCase ctx lemmas).toNormal registry.theory) := by
  refine CtxRealized.toNormal ?_
  obtain ⟨tv, iv, π, hπ, hall⟩ := h
  obtain ⟨X, hX, hXm⟩ := Seed.seedLemmas_eq lemmas ctx
  refine ⟨tv, iv, π, hπ, fun c hc => ?_⟩
  rw [show certifyCase ctx lemmas = X ++ ctx from hX] at hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨L, hLm, a, b, rfl⟩ := hXm c hc
    exact (NNFFormula.evalT_shift_closed registry.theory dt L.closed a b tv iv).mpr
      (hL L hLm hv.1 hv.2 tv iv)
  · exact hall c hc

/-- **The gap between a step case and the lemma is closed**: a trace that realizes the context
`certify` searches from for a step case, in normal form, its last position aside, realizes the
seed of the step case's conjunct and the restrictions (`Constraint.holds_toNormal`); so it
violates the conjunct (`Seed.violates_of_seedOf`) and
meets the restrictions, and violates the lemma under them; and the witness evaluator finds the
negation of that lemma true there, where it decides it (`TraceEval.evalG_of_evalT`).  The trace
need not end at the step case's last position. -/
theorem EvaluatorGap.of_stepCase {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmasF : List (NNFFormula Sig)} {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)} (hready : casesReady Rs φ = true)
    (hd : TraceEval.decidesB registry.theory ((φ.restricted Rs).toNNF false) = true)
    {ctx : Ctx Sig} (hctx : ctx ∈ stepCases Rs φ) :
    EvaluatorGap registry D lemmasF ((certifyCase ctx lemmas).toNormal registry.theory)
      (φ.restricted Rs) := by
  refine ⟨fun dt hv hr => ?_⟩
  obtain ⟨tv, iv, π, hπ, hall⟩ := hr
  simp only [stepCases, List.mem_map] at hctx
  obtain ⟨ψ, hψ, rfl⟩ := hctx
  obtain ⟨X, hX, -⟩ := Seed.seedLemmas_eq lemmas (stepCase Rs (conjuncts φ) ψ)
  -- the seed of the conjunct and the restrictions hold: they are no last position
  have hin : ∀ c ∈ caseSeed Rs ψ, c.holds registry dt tv iv π := fun c hc => by
    refine (Constraint.holds_toNormal registry dt tv iv c).mp
      (hall _ (Ctx.mem_withoutLast.mpr ⟨List.mem_map_of_mem ?_,
        (Constraint.isLast_toNormal _ c).trans ?_⟩))
    · rw [show certifyCase (stepCase Rs (conjuncts φ) ψ) lemmas = _ from hX]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hc))
    · simp only [caseSeed, List.mem_append, List.mem_map] at hc
      rcases hc with hc | ⟨r, -, rfl⟩
      · exact Seed.isLast_of_mem_seedOf hc
      · rfl
  simp only [casesReady, Bool.and_eq_true, List.all_eq_true] at hready
  obtain ⟨⟨hφc, hRsc⟩, -⟩ := hready
  obtain ⟨hφM, hφT⟩ := Seed.free_nil_of_closed hφc
  have hψc : (ψ.toNNF true).closed = true := by
    simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff, freeTermMetas_toNNF,
      freeTimeMetas_toNNF]
    exact ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        simpa [hφM] using Seed.freeMetas_of_mem_conjuncts hψ hx,
      List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
        simpa [hφT] using Seed.freeTimes_of_mem_conjuncts hψ hi⟩
  -- the trace violates the conjunct, and meets the restrictions
  have hnψ := Seed.violates_of_seedOf hψc hv.1
    ⟨tv, iv, π, hπ, fun c hc => hin c (List.mem_append_left _ hc)⟩
  have hRs : ∀ r ∈ Rs, r.evalT registry.theory dt (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV := fun r hr => by
    have h := hin (.formula (r.toNNF true)) (List.mem_append_right _ (List.mem_map_of_mem hr))
    simp only [Constraint.holds] at h
    rw [Seed.toNNF_true_evalT] at h
    obtain ⟨hrM, hrT⟩ := Seed.free_nil_of_closed (hRsc r hr)
    exact (evalT_closed_iff hrM hrT _ _ _ _ _ _).mp h
  have hn : ¬ (φ.restricted Rs).evalT registry.theory dt (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV := fun h =>
    hnψ ((Seed.conjuncts_evalT _ _ _ _ _).mp
      ((TraceFormula.evalT_restricted _ _ _ _ _ _).mp h hRs) ψ hψ)
  have hneg : ((φ.restricted Rs).neg.toNNF true).evalT registry.theory dt
      (TraceFormula.dummyTV Sig) TraceFormula.dummyIV :=
    (Seed.toNNF_false_evalT registry.theory dt (φ.restricted Rs) _ _).mpr hn
  have hd' : TraceEval.decidesB registry.theory ((φ.restricted Rs).neg.toNNF true) = true := hd
  unfold satisfiesB
  rw [TraceEval.evalG_of_evalT hd' hneg]

/-- **`certify by_induction` proves a lemma, reports an attack on it, or runs out of fuel.**  For
a model and a lemma `φ` under the restrictions `Rs` of the scope (`CasesScope`), whose searches run
with the data `D` of criteria `R` with graph sources `G`, certified as the plan checker's soundness
theorem asks, in any order of the moves (`heuristic`: `certify … ranked_by h`, a model's
`DefaultHeuristic`) and with the induction hypotheses of each step case marked (`hypotheses`, which
`certify by_induction` reads off the step case, `Induction.hypothesisFormulas`), neither of which
the plan checker or the scope reads (`checkLeafPlan_withSearch`, `CasesScope.withSearch`),
criteria that keep the prefixes of the traces they keep (`RedundancyCriteria.PrefixClosed`), with
reused lemmas that hold on every valid trace, and with any fuel:

* where the search answers `certify` a plan that hands no leaf to Lean's context for every step
  case (`Induction.stepCases`, each searched from with the lemmas seeded, `Induction.certifyCase`,
  in normal form, `Ctx.toNormal`), `φ` holds under `Rs` over the traces `R` keeps
  (`Induction.holdsNonRedundant_of_stepCases`);
* and what the search answers `certify` for each step case is such a plan, or a trace on which the
  Boolean the kernel evaluates before the tactic reports an attack is true (`Wanted.accepts`:
  the witness check against the negation of `φ` under `Rs`), and which violates `φ` under `Rs`, or
  a failure, and then only where the search ran out of fuel at every leaf it failed with.

From `certifyData_never_stuck` on each step case, the gap between the step case and the lemma
closed (`EvaluatorGap.of_stepCase`).  The criteria must keep prefixes, as the induction needs: its
step case is the shortest prefix of a trace they keep that violates the lemma. -/
theorem certify_never_stuck_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {B : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry B.deduction.deduction}
    (S : CasesScope registry D Rs φ lemmas heads B F)
    (hL : ∀ L ∈ lemmas, L.Holds)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    [hR : R.PrefixClosed]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    (hD : D = R.checkerData.withGraphSources G)
    (heuristic : Heuristic Sig) (hypotheses : Ctx Sig → List (NNFFormula Sig))
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    ((∀ ctx ∈ stepCases Rs φ, ∃ d, certifyData registry
        ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx)) lemmas fuel
        ((certifyCase ctx lemmas).toNormal registry.theory) raise
        (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse =
          .plan d ∧ d.leaves = []) →
      (φ.restricted Rs).HoldsNonRedundant registry R) ∧
    ∀ ctx ∈ stepCases Rs φ,
      (∃ d, certifyData registry ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx))
          lemmas fuel ((certifyCase ctx lemmas).toNormal registry.theory) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧
          d.leaves = []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx))
          ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx))
          lemmas fuel ((certifyCase ctx lemmas).toNormal registry.theory) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .trace d text ∧
        ¬ (φ.restricted Rs).evalT registry.theory (traceOfD registry w)
          (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) ∨
      (∃ ls msg, synthPlanE registry ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx))
          fuel ((certifyCase ctx lemmas).toNormal registry.theory) = .error ls ∧
        ls ≠ [] ∧
        (∀ l ∈ ls, OutOfFuel registry
          ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx)) l) ∧
        certifyData registry ((D.withHeuristic heuristic).withHypotheses (hypotheses ctx))
          lemmas fuel ((certifyCase ctx lemmas).toNormal registry.theory) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) := by
  have stuck := fun ctx (hctx : ctx ∈ stepCases Rs φ) =>
    certifyData_never_stuck
      (lemmas := ReusableLemma.seededFormulas lemmas
        ((certifyCase ctx lemmas).toNormal registry.theory))
      S.carrier ((S.withSearch (h := heuristic) (H := hypotheses ctx)).scope hctx)
      (LemmasHold.of_reused hL _)
      (EvaluatorGap.of_stepCase (lemmas := lemmas) S.ready S.negationDecided hctx) fuel lemmas
      raise builtinCriteria noun probablyFalse
  refine ⟨fun hplans => ?_, fun ctx hctx => ?_⟩
  · refine holdsNonRedundant_of_stepCases S.ready fun ctx hctx dt htr hfu hn hreal => ?_
    obtain ⟨d, hd, -⟩ := hplans ctx hctx
    exact certifyData_plan_refutes ((S.withSearch (h := heuristic) (H := hypotheses ctx)).scope hctx)
      R hsources (by rw [hD]) hd ⟨htr, hfu⟩ hn (realized_certifyCase hL ⟨htr, hfu⟩ hreal)
  · rcases stuck ctx hctx with ⟨-, d, -, -, -, -, hc, -, -, hleaves, -⟩ |
        ⟨w, d, text, he, ha, ht⟩ | hf
    · exact .inl ⟨d, hc, hleaves⟩
    · refine .inr (.inl ⟨w, d, text, he, ha, ht, fun h => ?_⟩)
      have hc : Witness.check registry (φ.restricted Rs).neg w = true := by
        unfold Wanted.accepts at ha
        split at ha
        · exact ((Bool.and_eq_true _ _).mp ha).1
        · exact ha
      exact evalT_of_check hc h
    · exact .inr (.inr hf)

/-! ## The statement about a `.spthy` lemma proved by induction -/

/-- **`certify by_induction` proves a `.spthy` lemma of the scope, reports an attack on it, or runs
out of fuel.**  For a model and a lemma `φ` under the restrictions `Rs` of the scope (`CasesScope`),
where the search for each step case runs with the data `certify` builds for the model
(`builtinData`: the built-in criteria's own data with the graph sources the frontend registers, the
model's source table, or the table refined by its sources lemmas, followed by its table of premise
goals where it has one), in any order of the moves (`heuristic`: `certify … ranked_by h`, a model's
`DefaultHeuristic`) and with the induction hypotheses of the step case marked (`hypotheses`, which
`certify by_induction` reads off the step case, `Induction.hypothesisFormulas`), neither of which
the plan checker or the scope reads (`checkLeafPlan_withSearch`, `CasesScope.withSearch`), with
graph sources certified as the statement about `certify` asks of a lemma (`hsources`, the condition
`LemmaScope.sourcesCertified`: each an entry of a source table of the scope whose seeds hold on the
traces the built-in criteria keep, or a source certified over those traces), for a lemma whose
bridges to the registry's attacker the kernel decides on the lemma under its restrictions
(`TraceFormula.stuckInvariantB`), with reused lemmas that hold, and with any fuel:

* where the search answers `certify` a plan that hands no leaf to Lean's context for every step
  case, `φ` holds under `Rs` as the `.spthy` file states it: against the textbook attacker, on
  every trace the restrictions admit (`ModuloTheory.HoldsUnder` over `GRuleRegistry.textbook`;
  with no restriction, this is `ModuloTheory.Holds` of `φ` itself, `ModuloTheory.holdsUnder_iff`);
* and what the search answers `certify` for each step case is such a plan, an attack whose trace
  violates `φ` under `Rs`, or a failure only where the search ran out of fuel at every leaf it
  failed with.

From `certify_never_stuck_cases`: the built-in criteria keep the prefixes of the traces they keep
(`RedundancyCriteria.PrefixClosed`), their evidence is sound by the model's facts about its rules
(`Builtin.evidence_sound`: `MergeFacts`), and the lemma over the traces they keep is the lemma
over every trace (`RedundancyCriteria.holds_iff`) and against the textbook attacker
(`TextbookAttacker.holdsUnder_iff`, with the model's `TextbookRequirements`), as in
`certify_proves_lemma`. -/
theorem certify_proves_lemma_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    [TextbookRequirements registry]
    {heads : List (TransparentHead registry)} {B : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry B.deduction.deduction}
    (hm : MergeFacts registry) {table premiseTable : List (SourceEntry Sig)}
    {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    (S : CasesScope registry (builtinData registry heads hm B F table premiseTable) Rs φ lemmas
      heads B F)
    (hsources : ∃ T, TableScope registry
        ((builtinData registry heads hm B F table premiseTable).withGraphSources []) T ∧
      SourcesCertified registry (builtinData registry heads hm B F table premiseTable) T
        (Builtin.criteria registry heads B F).NonRedundant)
    (hφ : (φ.restricted Rs).stuckInvariantB = true) (hL : ∀ L ∈ lemmas, L.Holds)
    {heuristic : Heuristic Sig} {hypotheses : Ctx Sig → List (NNFFormula Sig)}
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    ((∀ ctx ∈ stepCases Rs φ, ∃ d, certifyData registry
        (((builtinData registry heads hm B F table premiseTable).withHeuristic
          heuristic).withHypotheses (hypotheses ctx)) lemmas fuel
          ((certifyCase ctx lemmas).toNormal registry.theory) raise
        (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse =
          .plan d ∧ d.leaves = []) →
      ModuloTheory.HoldsUnder registry.textbook Rs φ) ∧
    ∀ ctx ∈ stepCases Rs φ,
      (∃ d, certifyData registry
          (((builtinData registry heads hm B F table premiseTable).withHeuristic
            heuristic).withHypotheses (hypotheses ctx)) lemmas fuel
            ((certifyCase ctx lemmas).toNormal registry.theory) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧
          d.leaves = []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry
          (((builtinData registry heads hm B F table premiseTable).withHeuristic
            heuristic).withHypotheses (hypotheses ctx))
          ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry
          (((builtinData registry heads hm B F table premiseTable).withHeuristic
            heuristic).withHypotheses (hypotheses ctx)) lemmas fuel
            ((certifyCase ctx lemmas).toNormal registry.theory) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .trace d text ∧
        ¬ (φ.restricted Rs).evalT registry.theory (traceOfD registry w)
          (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) ∨
      (∃ ls msg, synthPlanE registry
          (((builtinData registry heads hm B F table premiseTable).withHeuristic
            heuristic).withHypotheses (hypotheses ctx)) fuel
            ((certifyCase ctx lemmas).toNormal registry.theory) = .error ls ∧
        ls ≠ [] ∧
        (∀ l ∈ ls, OutOfFuel registry
          (((builtinData registry heads hm B F table premiseTable).withHeuristic
            heuristic).withHypotheses (hypotheses ctx)) l) ∧
        certifyData registry
          (((builtinData registry heads hm B F table premiseTable).withHeuristic
            heuristic).withHypotheses (hypotheses ctx)) lemmas fuel
            ((certifyCase ctx lemmas).toNormal registry.theory) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) := by
  let := Builtin.evidence registry heads hm B F
  have := Builtin.evidence_sound registry heads hm B F
  obtain ⟨T, hT, hG⟩ := hsources
  -- each graph source is certified: an entry of the scope's table by its plan check, with the
  -- criteria's own data, and every other source by its own certificate
  -- the table is checked with the criteria's own data
  have hdata : (builtinData registry heads hm B F table premiseTable).withGraphSources [] =
      (Builtin.criteria registry heads B F).checkerData := by
    rw [builtinData, CriteriaData.withGraphSources_twice,
      RedundancyCriteria.checkerData_withGraphSources_nil]
  have hsrc : ∀ g ∈ SourceEntry.graphSources table ++
      SourceEntry.graphSourcesWithPremises premiseTable,
      g.ExtendsOn registry (Builtin.criteria registry heads B F).NonRedundant :=
    fun g hg => match hG.sources g hg with
      | .inl ⟨_, he, h, hs⟩ => h ▸ SourceEntry.graphExtendsOn registry
          (Builtin.criteria registry heads B F)
          (hdata ▸ hT.checkedOn (Builtin.criteria registry heads B F).NonRedundant he hs)
      | .inr h => h
  obtain ⟨hplans, hcases⟩ := certify_never_stuck_cases S hL (Builtin.criteria registry heads B F)
    (G := SourceEntry.graphSources table ++ SourceEntry.graphSourcesWithPremises premiseTable)
    hsrc rfl heuristic hypotheses fuel raise builtinCriteria noun probablyFalse
  refine ⟨fun h => ?_, hcases⟩
  have hb : (φ.restricted Rs).bridgeableB = true := by
    simp only [TraceFormula.stuckInvariantB, Bool.and_eq_true] at hφ
    exact hφ.1.1
  exact (TextbookAttacker.holdsUnder_iff Rs hφ).mpr
    (((Builtin.criteria registry heads B F).holds_iff hb).mpr (hplans h))

end Tamalean.Metatheory.Refutation.Search
