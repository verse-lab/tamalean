import TamaleanCore.Clash
import TamaleanCore.Origination

/-!
# Verified refutation for the proof checker

The soundness counterpart of `clash`: in the exhaustive registry case-split, a
rule whose emitted actions (resp. concluded facts) *all* `clash` the query
provably cannot be the step that emitted (resp. concluded) it.  This is the
refutation half of the proof checker — every registry rule is either handled by
a sub-certificate or discharged here — and it needs only `clash`'s soundness,
never matcher completeness.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- A rule whose every action clashes the queried action cannot have emitted it
at step `i`. -/
theorem not_emitter_of_clash {dt : GDetailedTrace Sig} {Q : GActionPattern Sig}
    {qv : Sig.TermValuation} {i : Nat} (hi : i < dt.length)
    (hmem : (Q.eval qv) ∈ dt[i].label)
    (hclash : dt[i].lawfulRule.rule.actions.all (fun ap => ap.clash Q) = true) : False := by
  rw [GStep.mem_label] at hmem
  obtain ⟨ap, hap, hev⟩ := hmem
  exact GActionPattern.clash_sound (List.all_eq_true.mp hclash ap hap) dt[i].valuation qv hev

/-- A rule whose every conclusion clashes the queried fact cannot have concluded
it at step `k`. -/
theorem not_producer_of_clash {dt : GDetailedTrace Sig} {F : GFactPattern Sig}
    {qv : Sig.TermValuation} {k : Nat} (hk : k < dt.length)
    (hmem : (F.eval qv) ∈ dt[k].conclusion)
    (hclash : dt[k].lawfulRule.rule.conclusions.all (fun fp => fp.clash F) = true) : False := by
  rw [GStep.mem_conclusion] at hmem
  obtain ⟨fp, hfp, hev⟩ := hmem
  exact GFactPattern.clash_sound (List.all_eq_true.mp hclash fp hfp) dt[k].valuation qv hev

end TamaleanCore
