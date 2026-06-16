import TamaleanCore.Freshness
import TamaleanCore.CertCheck

/-!
# Freshness-collision checking (wiring `fresh_consumed_unique` for the tactic)

To let the tactic discharge `A(n) @ i  &  B(n) @ j  ⟹  #i = #j`, we need the
**action→premise bridge**: observing `A(n) @ i` forces step `i` to consume
`Fr n`.  This is the freshness analogue of `actionCoverage`: every rule action
that could emit `A` (does not `clash`) must *match* `A` and the rule must consume
`Fr n` (with the fresh term determined by the action).  `freshConsume_sound`
turns the decidable check into the premise membership, and `freshCollision_sound`
combines two of them through `fresh_consumed_unique` to conclude `i = j`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- Every rule action that can emit `A` matches it and the rule consumes
`Fr nPat`, the fresh term being determined by the action (`metas ⊆ ap.metas`). -/
def freshConsumeCheck (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (nPat : Sig.GTermPattern) : Bool :=
  (List.range registry.rules.length).all fun k =>
    match registry.rules[k]? with
    | none => true
    | some lr => lr.rule.actions.all fun ap =>
        ap.clash A ||
        (match matchActionPat ap A [] with
         | none => false
         | some σ =>
           lr.rule.premises.any fun fp =>
             fp.metas.all (· ∈ ap.metas) && decide (fp.subst σ.toSubst = .Fr nPat))

/-- A `Fr` fact in a step's premise is in its linear part. -/
theorem mem_filterLinear_Fr {s : Multiset (GFact Sig)} {t : Sig.GTerm}
    (h : GFact.Fr t ∈ s) : GFact.Fr t ∈ filterLinear s :=
  Multiset.mem_filter.mpr ⟨h, by simp⟩

/-- **The bridge.**  If every emitter of `A` is checked to consume `Fr nPat`,
then observing `A(n) @ i` means step `i` consumes `Fr n`. -/
theorem freshConsume_sound (registry : GRuleRegistry Sig) {A : GActionPattern Sig}
    {nPat : Sig.GTermPattern} (hchk : freshConsumeCheck registry A nPat = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (A.eval qv) i) :
    GFact.Fr (nPat.eval qv) ∈ filterLinear (dt[i]'hobs.1).premise := by
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  rw [GStep.mem_label] at hL
  obtain ⟨ap', hap', haev⟩ := hL
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hcj := (List.all_eq_true.mp hchk) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcap := (List.all_eq_true.mp hcj) ap' hap'
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hclash | hmatch
  · exact absurd haev (GActionPattern.clash_sound hclash dt[i].valuation qv)
  · cases hm : matchActionPat ap' A [] with
    | none => rw [hm] at hmatch; simp at hmatch
    | some σ =>
      rw [hm, List.any_eq_true] at hmatch
      obtain ⟨fp, hfpmem, hfpcond⟩ := hmatch
      rw [Bool.and_eq_true, decide_eq_true_eq] at hfpcond
      obtain ⟨hfpmetas, hfpsubst⟩ := hfpcond
      have hagree := val_agree_of_matchAction hm haev
      have hcovm : ∀ id ∈ fp.metas, dt[i].valuation id = (σ.toSubst id).eval qv := by
        intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp hfpmetas id hid))
      have heval : fp.eval dt[i].valuation = (GFactPattern.Fr nPat).eval qv := by
        rw [factTarget_eval hcovm, hfpsubst]
      apply mem_filterLinear_Fr
      rw [GStep.mem_premise]
      exact ⟨fp, hfpmem, by rw [heval]; rfl⟩

/-- **Freshness collision.**  If two observed actions both carry the fresh term
`n` and each forces its step to consume `Fr n`, the two steps coincide. -/
theorem freshCollision_sound (registry : GRuleRegistry Sig) (hwf : registry.frFromFresh)
    {A B : GActionPattern Sig} {nPat : Sig.GTermPattern}
    (hca : freshConsumeCheck registry A nPat = true)
    (hcb : freshConsumeCheck registry B nPat = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (qv : Sig.TermValuation) {i j : Nat}
    (hoa : dt.actionAtIdx (A.eval qv) i) (hob : dt.actionAtIdx (B.eval qv) j) :
    i = j :=
  fresh_consumed_unique hwf htr hfu hoa.1 hob.1
    (freshConsume_sound registry hca htr qv hoa)
    (freshConsume_sound registry hcb htr qv hob)

end TamaleanCore
