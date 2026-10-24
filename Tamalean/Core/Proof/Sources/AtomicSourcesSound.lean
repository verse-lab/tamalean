import Tamalean.Engine.Proof.Sources.AtomicSources
import Tamalean.Core.Normalized.StandardRegistrySound
import Tamalean.Core.Proof.Sources.TraceFacts
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Sources.Deduction

/-!
# The context guard of an honest fresh name: the proofs

What the guard says of the context it finds a slot in.  The code it is about is in
`AtomicSources.lean`.
-/

namespace Tamalean.Core.AtomicSources

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The context guard -/

theorem ne_genFresh_of_isGenFreshRule_false {R : GLawfulProtocolRule Sig}
    (h : isGenFreshRule R = false) : R ≠ AttackerRules.genFresh Sig := by
  intro heq
  rw [isGenFreshRule, heq] at h
  simp at h

/-- What the guard witnesses: the `Fr` consumption constraint, and a recorded non-`gen_fresh`
rule at the same slot. -/
theorem honestFreshSlot_mem {t : Sig.GTermPattern} {ctx : Ctx Sig} {slot : TimeMetaId}
    (h : honestFreshSlot? t ctx = some slot) :
    Constraint.frPremise t slot ∈ ctx ∧
      ∃ R, Constraint.ruleAt R slot ∈ ctx ∧ isGenFreshRule R = false := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | frPremise t' slot' =>
      simp only at heq
      split at heq
      next hcond =>
        simp only [Option.some.injEq] at heq
        subst heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨rfl, hany⟩ := hcond
        obtain ⟨c', hc', hc'eq⟩ := List.any_eq_true.mp hany
        cases c' with
        | ruleAt R slot'' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'eq
            obtain ⟨rfl, hgf⟩ := hc'eq
            exact ⟨hc, R, hc', hgf⟩
        | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
            | conclusionAt _ _ | node _ _
            | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ =>
            simp at hc'eq
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ | conclusionAt _ _
      | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ => simp at heq

/-- The guard really does witness an honest freshness use. -/
theorem honestFreshUse_of_slot {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {t : Sig.GTermPattern} {slot : TimeMetaId} (h : honestFreshSlot? t ctx = some slot) :
    HonestFreshUse dt (registry.theory.normTerm (t.eval tv)) := by
  obtain ⟨hfr, R, hrule, hgf⟩ := honestFreshSlot_mem h
  obtain ⟨hlen, hfrPrem⟩ := henv _ hfr
  obtain ⟨_hlen', hruleEq⟩ := henv _ hrule
  refine ⟨iv slot, hlen, ?_, ?_⟩
  · simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hfrPrem
  rw [hruleEq]
  exact ne_genFresh_of_isGenFreshRule_false hgf

end Tamalean.Core.AtomicSources
