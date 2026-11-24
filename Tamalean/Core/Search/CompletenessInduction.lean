module

public import Tamalean.Core.Search.Completeness
public import Tamalean.Core.Search.TraceInductionSound
public import Tamalean.Core.Normalized.WitnessSound

/-!
# The completeness statement for a lemma proved by induction on its latest time point

An induction on the position of the latest time point of a lemma `φ` proves it by its step lemmas
(`Induction.steps`), running `certify` on each, an ordinary lemma.  `certify by_induction` no
longer enters them: it takes Tamarin's step cases (`Induction.stepCases`), which the statement here
does not cover.  The statements about `certify` apply to each step lemma of the scope as they are
(`certify_proves`), and their answers transfer to `φ` (`certify_never_stuck_induction`): plans for all the step lemmas prove `φ`
(`Induction.implies_steps`), and the trace of an attack on a step lemma violates `φ`, at the same
instance (`Induction.evalT_of_mem_steps`: a step lemma only adds hypotheses to the antecedent of
a conjunct of `φ`).  The scope is asked of each step lemma (`LemmaScope`), whose conditions the
kernel decides on it as on any lemma; that the step lemmas of a lemma of the scope are of the scope
is not proved.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-- **The step lemmas prove a lemma, or give an attack on it, or the search runs out of fuel.**
For a model and a lemma `φ` the induction on its latest time point takes (`Induction.ready`), each of whose step lemmas is of the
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

end Tamalean.Core.Refutation.Search
