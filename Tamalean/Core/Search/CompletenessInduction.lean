module

public import Tamalean.Core.Search.Completeness
public import Tamalean.Core.Search.TraceInductionSound
public import Tamalean.Core.Search.InductionStepSound
import Tamalean.Core.Search.GuardedSeed
public import Tamalean.Core.Normalized.WitnessSound

/-!
# The completeness statements for a lemma proved by induction

`certify by_induction` proves a lemma `φ` under restrictions `Rs` by Tamarin's induction: it runs
`certify`'s search on each step case of the lemma (`Induction.stepCases`), with the reused lemmas
seeded in front of it (`Induction.certifyCase`).  A step case is a context like the seed of a
lemma, with a last position (`Constraint.last`), which the scope admits (`SeedScope.formulas`).
So the statements about `certify` from a seed apply to each step case of the scope as they are
(`certifyData_never_stuck`), and their answers transfer to `φ` (`certify_never_stuck_cases`):
plans for all the step cases prove `φ` under `Rs` over the traces criteria keep that keep the
prefixes of the traces they keep (`Induction.holdsNonRedundant_of_stepCases`), and the trace of
an attack the search reports for a step case violates `φ` under `Rs`, since the kernel's check
of the trace is against that lemma.  The scope is asked of each step case (`CasesScope`), whose
conditions the kernel decides on the lemma.

`certify_never_stuck_induction` is about the step lemmas of an induction on the position of the
latest time point of a lemma (`Induction.steps`), which no tactic enters any more: it runs
`certify` on each, an ordinary lemma, so the statements about `certify` apply to each step lemma
of the scope as they are (`certify_proves`), and their answers transfer to `φ`.  Plans for all the
step lemmas prove `φ` (`Induction.implies_steps`), and the trace of an attack on a step lemma
violates `φ`, at the same instance (`Induction.evalT_of_mem_steps`: a step lemma only adds
hypotheses to the antecedent of a conjunct of `φ`).  The scope is asked of each step lemma
(`LemmaScope`), whose conditions the kernel decides on it as on any lemma; that the step lemmas of
a lemma of the scope are of the scope is not proved.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Witness Tamalean.Core.Refutation.Induction Tamalean.Core.Refutation.Seed

variable {Sig : GProtocolSignature}

/-- **The step lemmas prove a lemma, or give an attack on it, or the search runs out of fuel.**
The step lemmas are those of an induction on the latest time point of a lemma, which no tactic
enters any more; `certify by_induction` refutes Tamarin's step cases
(`certify_never_stuck_cases`).  For a model and a lemma `φ` the induction on its latest time point
takes (`Induction.ready`), each of whose step lemmas is of the
scope (`LemmaScope`), whose searches run with the data of criteria `R` with graph sources `G`,
certified as the plan checker's soundness theorem asks, with reused lemmas that hold on every valid
trace, and with any fuel:

* where the search answers `certify` a plan that hands no leaf to Lean's context for every step
  lemma, `φ` holds over the traces `R` keeps;
* and what the search answers `certify` for each step lemma is such a plan, or a trace on which the
  Boolean the kernel evaluates before the tactic reports an attack on the step lemma is true
  (`Wanted.accepts`), and which violates `φ`, or a failure, and then only where the search ran out
  of fuel at every leaf it failed with.

From `certify_proves` on each step lemma. -/
theorem certify_never_stuck_induction {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {B : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry B.deduction.deduction}
    (hφ : Induction.ready φ = true)
    (S : ∀ ψ ∈ Induction.steps φ, LemmaScope registry D ψ lemmas heads B F)
    (hL : ∀ L ∈ lemmas, L.Holds)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    (hD : D = R.checkerData.withGraphSources G)
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    ((∀ ψ ∈ Induction.steps φ, ∃ d, certifyData registry D lemmas fuel
        (Seed.certifySeed ψ lemmas) raise (some ⟨ψ.neg, builtinCriteria, noun⟩) probablyFalse =
          .plan d ∧ d.leaves = []) →
      φ.HoldsNonRedundant registry R) ∧
    ∀ ψ ∈ Induction.steps φ,
      (∃ d, certifyData registry D lemmas fuel (Seed.certifySeed ψ lemmas) raise
          (some ⟨ψ.neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧ d.leaves = []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨ψ.neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry D lemmas fuel (Seed.certifySeed ψ lemmas) raise
          (some ⟨ψ.neg, builtinCriteria, noun⟩) probablyFalse = .trace d text ∧
        ¬ φ.evalT registry.theory (traceOfD registry w) (TraceFormula.dummyTV Sig)
          TraceFormula.dummyIV) ∨
      (∃ ls msg, synthPlanE registry D fuel (Seed.certifySeed ψ lemmas) = .error ls ∧
        ls ≠ [] ∧ (∀ l ∈ ls, OutOfFuel registry D l) ∧
        certifyData registry D lemmas fuel (Seed.certifySeed ψ lemmas) raise
          (some ⟨ψ.neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) := by
  refine ⟨fun hplans => ?_, fun ψ hψ => ?_⟩
  · refine Induction.holdsNonRedundant_of_implies (Induction.implies_steps hφ) fun ψ hψ => ?_
    obtain ⟨d, hd, -⟩ := hplans ψ hψ
    rcases certify_proves (S ψ hψ) hL R hsources hD fuel raise builtinCriteria noun
        probablyFalse with ⟨_, -, -, hh⟩ | ⟨_, _, _, -, -, ht⟩ | ⟨_, _, -, -, -, hf⟩
    · exact hh
    · rw [hd] at ht; cases ht
    · rw [hd] at hf; cases hf
  · rcases certify_proves (S ψ hψ) hL R hsources hD fuel raise builtinCriteria noun
        probablyFalse with ⟨d, hd, hl, -⟩ | ⟨w, d, text, he, ha, ht⟩ | hf
    · exact .inl ⟨d, hd, hl⟩
    · refine .inr (.inl ⟨w, d, text, he, ha, ht, fun h => ?_⟩)
      -- the trace violates the step lemma, which holds wherever the lemma does
      have hc : Witness.check registry ψ.neg w = true := by
        unfold Wanted.accepts at ha
        split at ha
        · exact ((Bool.and_eq_true _ _).mp ha).1
        · exact ha
      exact evalT_of_check hc (Induction.evalT_of_mem_steps hψ _ _ _ _ h)
    · exact .inr (.inr hf)

/-! ## The step cases of Tamarin's induction -/

/-- **The scope of the statement about a lemma proved by Tamarin's induction**: a model
(`ModelScope`) whose search runs with the built-in criteria (`CriteriaScope`), and a lemma
`φ` under the restrictions `Rs`, with reused lemmas `lemmas`, each condition a Boolean the kernel
evaluates:
* the induction takes the lemma (`Induction.casesReady`): the lemma and its restrictions are
  closed, each conjunct holds on the empty trace under the restrictions that may fail on a prefix
  (the base case, `Induction.holdsOnEmpty`), and every existential time point of a hypothesis is
  guarded;
* the context `certify` searches from for each step case (`Induction.certifyCase`: the step case,
  with the reused lemmas seeded) passes the checks of the seed's part of the scope
  (`Ctx.seedScopeB`, `SeedScope`), a last position next to its formulas;
* the witness evaluator decides the negation of the lemma under its restrictions
  (`TraceEval.decidesB`). -/
structure CasesScope (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig)
    (lemmas : List (ReusableLemma registry)) (heads : List (TransparentHead registry))
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) : Prop where
  model : ModelScope registry D
  criteria : CriteriaScope registry D heads R F
  ready : casesReady Rs φ = true
  cases : ∀ ctx ∈ stepCases Rs φ, (certifyCase ctx lemmas).seedScopeB registry.theory = true
  negationDecided : TraceEval.decidesB registry.theory ((φ.restricted Rs).toNNF false) = true

/-- A step case of a lemma of the scope gives a seed of the scope. -/
theorem CasesScope.scope {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (S : CasesScope registry D Rs φ lemmas heads R F) {ctx : Ctx Sig}
    (hctx : ctx ∈ stepCases Rs φ) : Scope registry D (certifyCase ctx lemmas) heads R F :=
  { model := S.model, seed := SeedScope.of_seedScopeB (S.cases ctx hctx), criteria := S.criteria }

/-- **A trace that realizes a step case realizes the context `certify` searches from for it**,
where the reused lemmas hold on every valid trace: the lemmas seeded in front of the step case are
reused lemmas with their variables moved up (`Seed.seedLemmas_eq`), which a closed lemma does not
notice (`NNFFormula.evalT_shift_closed`). -/
theorem realized_certifyCase {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {lemmas : List (ReusableLemma registry)} (hL : ∀ L ∈ lemmas, L.Holds)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (h : CtxRealized registry dt ctx) :
    CtxRealized registry dt (certifyCase ctx lemmas) := by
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
`certify` searches from for a step case, its last position aside, realizes the seed of the step
case's conjunct and the restrictions; so it violates the conjunct (`Seed.violates_of_seedOf`) and
meets the restrictions, and violates the lemma under them; and the witness evaluator finds the
negation of that lemma true there, where it decides it (`TraceEval.evalG_of_evalT`).  The trace
need not end at the step case's last position. -/
theorem EvaluatorGap.of_stepCase {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmasF : List (NNFFormula Sig)} {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    {lemmas : List (ReusableLemma registry)} (hready : casesReady Rs φ = true)
    (hd : TraceEval.decidesB registry.theory ((φ.restricted Rs).toNNF false) = true)
    {ctx : Ctx Sig} (hctx : ctx ∈ stepCases Rs φ) :
    EvaluatorGap registry D lemmasF (certifyCase ctx lemmas) (φ.restricted Rs) := by
  refine ⟨fun dt hv hr => ?_⟩
  obtain ⟨tv, iv, π, hπ, hall⟩ := hr
  simp only [stepCases, List.mem_map] at hctx
  obtain ⟨ψ, hψ, rfl⟩ := hctx
  obtain ⟨X, hX, -⟩ := Seed.seedLemmas_eq lemmas (stepCase Rs (conjuncts φ) ψ)
  -- the seed of the conjunct and the restrictions hold: they are no last position
  have hin : ∀ c ∈ caseSeed Rs ψ, c.holds registry dt tv iv π := fun c hc => by
    refine hall c (Ctx.mem_withoutLast.mpr ⟨?_, ?_⟩)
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
with the data of criteria `R` with graph sources `G`, certified as the plan checker's soundness
theorem asks, criteria that keep the prefixes of the traces they keep
(`RedundancyCriteria.PrefixClosed`), with reused lemmas that hold on every valid trace, and with
any fuel:

* where the search answers `certify` a plan that hands no leaf to Lean's context for every step
  case (`Induction.stepCases`, each searched from with the lemmas seeded,
  `Induction.certifyCase`), `φ` holds under `Rs` over the traces `R` keeps
  (`Induction.holdsNonRedundant_of_stepCases`);
* and what the search answers `certify` for each step case is such a plan, or a trace on which the
  Boolean the kernel evaluates before the tactic reports an attack is true (`Wanted.accepts`:
  the witness check against the negation of `φ` under `Rs`), and which violates `φ` under `Rs`, or
  a failure, and then only where the search ran out of fuel at every leaf it failed with.

From `certifyData_never_stuck` on each step case, the gap between the step case and the lemma
closed (`EvaluatorGap.of_stepCase`).  The criteria must keep prefixes, as the induction needs: its
step case is the shortest prefix of a trace they keep that violates the lemma. -/
theorem certify_never_stuck_cases {registry : GRuleRegistry Sig}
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
    (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    ((∀ ctx ∈ stepCases Rs φ, ∃ d, certifyData registry D lemmas fuel (certifyCase ctx lemmas)
        raise (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse =
          .plan d ∧ d.leaves = []) →
      (φ.restricted Rs).HoldsNonRedundant registry R) ∧
    ∀ ctx ∈ stepCases Rs φ,
      (∃ d, certifyData registry D lemmas fuel (certifyCase ctx lemmas) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .plan d ∧
          d.leaves = []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩ w = true ∧
        certifyData registry D lemmas fuel (certifyCase ctx lemmas) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .trace d text ∧
        ¬ (φ.restricted Rs).evalT registry.theory (traceOfD registry w)
          (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) ∨
      (∃ ls msg, synthPlanE registry D fuel (certifyCase ctx lemmas) = .error ls ∧
        ls ≠ [] ∧ (∀ l ∈ ls, OutOfFuel registry D l) ∧
        certifyData registry D lemmas fuel (certifyCase ctx lemmas) raise
          (some ⟨(φ.restricted Rs).neg, builtinCriteria, noun⟩) probablyFalse = .failure msg) := by
  have stuck := fun ctx (hctx : ctx ∈ stepCases Rs φ) =>
    certifyData_never_stuck (lemmas := ReusableLemma.seededFormulas lemmas (certifyCase ctx lemmas))
      (S.scope hctx) (LemmasHold.of_reused hL _)
      (EvaluatorGap.of_stepCase (lemmas := lemmas) S.ready S.negationDecided hctx) fuel lemmas
      raise builtinCriteria noun probablyFalse
  refine ⟨fun hplans => ?_, fun ctx hctx => ?_⟩
  · refine holdsNonRedundant_of_stepCases S.ready fun ctx hctx dt htr hfu hn hreal => ?_
    obtain ⟨d, hd, -⟩ := hplans ctx hctx
    exact certifyData_plan_refutes (S.scope hctx) R hsources hD hd ⟨htr, hfu⟩ hn
      (realized_certifyCase hL ⟨htr, hfu⟩ hreal)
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

end Tamalean.Core.Refutation.Search
