import Tamalean.Engine.Proof.Checker.Edges
import Tamalean.Core.Proof.Checker.NodeEqSound

/-!
# Soundness of edge uniqueness

`edgeUnique_extends`: the case of the reduction `edgeUnique e₁ e₂` (`Edges.lean`) holds under the
valuations under which the context does, on every trace; so the reduction is sound
(`edgeUnique_sound`).  Two edges into one premise name its provider, which the provider assignment
gives once (`Providers.provider_unique`); two edges out of one linear conclusion name two premises
it supplies, which are one (`Providers.linear_supplies_one`).  The conclusion is linear because
the node at its step says so: the node's conclusion pattern there is linear, and evaluation keeps
the head of a fact.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Whether a fact is persistent is read off its head, which evaluation keeps. -/
theorem GFactPattern.isPersistent_evalT (T : GTheory Sig) (F : GFactPattern Sig)
    (tv : Sig.TermValuation) : (F.evalT T tv).isPersistent = !F.isLinear := by
  cases F <;> simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms,
    GFactPattern.isLinear]

/-- **Two slots `sameSlot` relates are one time point.** -/
theorem sameSlot_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s t : TimeMetaId}
    (h : sameSlot ctx s t = true) : iv s = iv t := by
  simp only [sameSlot, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with rfl | h
  · rfl
  · have hcls := slotClasses_sound registry henv
    have hs := classRep_sound hcls s.val
    have ht := classRep_sound hcls t.val
    rw [h] at hs
    exact hs.symm.trans ht

/-- **A conclusion `linearConclusionAt` names is linear**: the node at the slot has a linear
conclusion pattern there, and the step's conclusion is an evaluation of the rule's pattern, which
the node's is an instance of. -/
theorem linearConclusionAt_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s : TimeMetaId} {k : Nat}
    (h : linearConclusionAt ctx s k = true) {f : GFact Sig}
    (hf : dt.conclusion? (iv s) k = some f) : f.isPersistent = false := by
  simp only [linearConclusionAt, List.any_eq_true] at h
  obtain ⟨n, hn, hlin⟩ := h
  split at hlin
  · rename_i C hC
    obtain ⟨hs, _, hconc⟩ := node_conclusion? (henv _ (mem_nodesAt hn))
    have hstep := hconc k
    rw [hC] at hstep
    obtain ⟨hs', hf'⟩ := GDetailedTrace.conclusion?_eq_some.mp hf
    simp only [GStep.conclusion?, Option.map_eq_some_iff] at hf'
    obtain ⟨C', hC', rfl⟩ := hf'
    rw [hC'] at hstep
    simp only [Option.map_some, Option.some.injEq] at hstep
    rw [GFactPattern.isPersistent_evalT]
    have := congrArg GFact.isPersistent hstep
    rw [GFactPattern.isPersistent_evalT, GFactPattern.isPersistent_evalT] at this
    rw [this, hlin]
    rfl
  · simp at hlin

/-- The meaning of an edge of the context. -/
private theorem edge_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s t : TimeMetaId} {k l : Nat}
    (h : ctx.contains (.edge s k t l) = true) :
    ∃ f, iv s < iv t ∧ dt.conclusion? (iv s) k = some f ∧ dt.premise? (iv t) l = some f ∧
      π (iv t) l = some (iv s, k) :=
  henv _ (List.contains_iff_mem.mp h)

/-- The equality of two slots the realization puts at one time point holds. -/
private theorem eqIdx_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {s t : TimeMetaId} (h : iv s = iv t) :
    (Constraint.eqIdx s t : Constraint Sig).holds registry dt tv iv π := by
  by_cases hst : s.val ≤ t.val
  · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using h
  · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      using h.symm

/-- **`edgeUnique`, extending the valuation**, on every trace: into one premise, the provider
assignment names one conclusion (DG2₁); out of one linear conclusion, it supplies one premise
(DG3).  Where the indices that must be equal differ, the context holds nowhere; otherwise the one
case adds an equality of time points that the context's valuations have. -/
theorem edgeUnique_extends (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {e₁ e₂ : EdgePos} {cases : List (Supply × Ctx Sig)}
    (hnext : next.Bounds ctx)
    (hred : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation} (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨s, k, t, l⟩ := e₁
  obtain ⟨s', k', t', l'⟩ := e₂
  simp only [checkEdgeUniqueReduction] at hred
  split_ifs at hred with hmem hpre hk hconc hl
  · -- two edges into one premise
    simp only [Bool.and_eq_true] at hmem hpre
    obtain ⟨f, _, _, _, hπ₁⟩ := edge_holds henv hmem.1
    obtain ⟨f', _, _, _, hπ₂⟩ := edge_holds henv hmem.2
    have ht := sameSlot_sound registry henv hpre.2
    have hll : l = l' := by simpa using hpre.1
    rw [← ht, ← hll, hπ₁] at hπ₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hπ₂
    simp only [Option.some.injEq] at hred
    subst hred
    exact ⟨_, List.mem_singleton_self _, .cons hnext henv (eqIdx_holds hπ₂.1)⟩
  · -- into one premise, from two conclusion indices: no realization
    simp only [Bool.and_eq_true] at hmem hpre
    obtain ⟨f, _, _, _, hπ₁⟩ := edge_holds henv hmem.1
    obtain ⟨f', _, _, _, hπ₂⟩ := edge_holds henv hmem.2
    have ht := sameSlot_sound registry henv hpre.2
    have hll : l = l' := by simpa using hpre.1
    rw [← ht, ← hll, hπ₁] at hπ₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hπ₂
    exact absurd (by simpa using hπ₂.2) hk
  · -- two edges out of one linear conclusion
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hmem hconc
    obtain ⟨⟨hkk, hs⟩, hlin⟩ := hconc
    have hkk : k = k' := by simpa using hkk
    have hss := sameSlot_sound registry henv hs
    obtain ⟨f, _, hc₁, hp₁, hπ₁⟩ := edge_holds henv hmem.1
    obtain ⟨f', _, hc₂, hp₂, hπ₂⟩ := edge_holds henv hmem.2
    rw [← hss, ← hkk] at hc₂ hπ₂
    have hlinf : f.isPersistent = false := by
      rcases hlin with hlin | hlin
      · exact linearConclusionAt_sound registry henv hlin hc₁
      · exact linearConclusionAt_sound registry henv hlin (by rw [← hss]; exact hc₁)
    obtain ⟨htt, _⟩ := hπ.linear_supplies_one hc₁ hlinf hp₁ hp₂ hπ₁ hπ₂
    simp only [Option.some.injEq] at hred
    subst hred
    exact ⟨_, List.mem_singleton_self _, .cons hnext henv (eqIdx_holds htt)⟩
  · -- out of one linear conclusion, into two premise indices: no realization
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hmem hconc
    obtain ⟨⟨hkk, hs⟩, hlin⟩ := hconc
    have hkk : k = k' := by simpa using hkk
    have hss := sameSlot_sound registry henv hs
    obtain ⟨f, _, hc₁, hp₁, hπ₁⟩ := edge_holds henv hmem.1
    obtain ⟨f', _, hc₂, hp₂, hπ₂⟩ := edge_holds henv hmem.2
    rw [← hss, ← hkk] at hc₂ hπ₂
    have hlinf : f.isPersistent = false := by
      rcases hlin with hlin | hlin
      · exact linearConclusionAt_sound registry henv hlin hc₁
      · exact linearConclusionAt_sound registry henv hlin (by rw [← hss]; exact hc₁)
    obtain ⟨_, hll⟩ := hπ.linear_supplies_one hc₁ hlinf hp₁ hp₂ hπ₁ hπ₂
    exact absurd (by simpa using hll) hl

/-- **`edgeUnique` soundness**: a realized context has a realized case
(`edgeUnique_extends`). -/
theorem edgeUnique_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {next : Supply} (ctx : Ctx Sig) (e₁ e₂ : EdgePos) (cases : List (Supply × Ctx Sig))
    (hnext : next.Bounds ctx)
    (hred : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (edgeUnique_extends registry hnext hred hπ henv)

end Tamalean.Core.Refutation.Checker
