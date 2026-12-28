module

public import Tamalean.Engine.Proof.Sources.AtomicSources
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Normalized.Semantics
import Tamalean.Metatheory.Proof.Sources.TraceFacts
public import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Proof.Sources.Deduction
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import Tamalean.Metatheory.Normalized.NodeSound

/-!
# The context guard of an honest fresh name: the proofs

What the guard says of the context it finds a slot in.  The code it is about is in
`AtomicSources.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.AtomicSources
open Tamalean.Engine Tamalean.Engine.AtomicSources

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The context guard -/

theorem ne_genFresh_of_isGenFreshRule_false {R : GLawfulProtocolRule Sig}
    (h : isGenFreshRule R = false) : R ≠ AttackerRules.genFresh Sig := by
  intro heq
  rw [isGenFreshRule, heq] at h
  simp at h

/-- What the guard witnesses: a node that takes the fresh name `t` (an `Fr t` premise), and a
node of a non-`gen_fresh` rule at the same slot. -/
theorem honestFreshSlot_mem {t : Sig.GTermPattern} {ctx : Ctx Sig} {slot : TimeMetaId}
    (h : honestFreshSlot? t ctx = some slot) :
    (∃ m, Constraint.node slot m ∈ ctx ∧ GFactPattern.Fr t ∈ m.premises) ∧
      ∃ n, Constraint.node slot n ∈ ctx ∧ isGenFreshRule n.rule = false := by
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? h)
  cases c with
  | node slot' m =>
      obtain ⟨t', ht', heq⟩ := List.mem_filterMap.mp hs
      split at heq
      next hcond =>
        cases heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨rfl, hany⟩ := hcond
        obtain ⟨c', hc', hc'eq⟩ := List.any_eq_true.mp hany
        cases c' with
        | node slot'' n =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'eq
            obtain ⟨rfl, hgf⟩ := hc'eq
            exact ⟨⟨m, hc, Node.fr_mem_premises_of_freshTaken ht'⟩, n, hc', hgf⟩
        | _ => simp at hc'eq
      next _ => cases heq
  | _ => simp at hs

/-- **The step at the guard's slot consumes the fresh name**, on a valid trace. -/
theorem honestFreshSlot_fr {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (htr : registry.DetailedTraces dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {t : Sig.GTermPattern} {slot : TimeMetaId} (h : honestFreshSlot? t ctx = some slot) :
    ∃ h : iv slot < dt.length,
      (GFactPattern.Fr t).evalT registry.theory tv ∈ filterLinear (dt[iv slot]'h).premise := by
  obtain ⟨⟨m, hm, hFr⟩, -⟩ := honestFreshSlot_mem h
  obtain ⟨hlen, hmem⟩ := Node.premise_mem htr (henv _ hm) hFr
  refine ⟨hlen, Multiset.mem_filter.mpr ⟨hmem, ?_⟩⟩
  simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.eval, GFact.mapTerms]

/-- The guard really does witness an honest freshness use. -/
theorem honestFreshUse_of_slot {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (htr : registry.DetailedTraces dt) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {t : Sig.GTermPattern} {slot : TimeMetaId} (h : honestFreshSlot? t ctx = some slot) :
    HonestFreshUse dt (registry.theory.normTerm (t.eval tv)) := by
  obtain ⟨-, R, hrule, hgf⟩ := honestFreshSlot_mem h
  obtain ⟨hlen, hfrPrem⟩ := honestFreshSlot_fr htr henv h
  obtain ⟨_hlen', hruleEq, -⟩ := henv _ hrule
  refine ⟨iv slot, hlen, ?_, ?_⟩
  · simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFact.eval, GFact.mapTerms] using hfrPrem
  rw [hruleEq]
  exact ne_genFresh_of_isGenFreshRule_false hgf

end Tamalean.Metatheory.AtomicSources
