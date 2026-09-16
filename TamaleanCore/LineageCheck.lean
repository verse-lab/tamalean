import TamaleanCore.CertCheck
import TamaleanCore.Lineage

/-!
# Decidable lineage cover: per-step `linProduces ≤ linConsumes` from a registry check

`uniquelyProduced_link` needs, per link, the per-step cover
`∀ ra ∈ dt, linProduces Lₘ ≤ linConsumes Lₚᵣₑᵥ`.  This module derives that from a
**decidable** registry check `lineageCoverCheck Lm Lprev`, so a uniqueness chain
becomes a list of checks (no hand-supplied covers).  Two ingredients:

* **prod≤1** — at most one rule conclusion can produce `Lm` (`≤ 1` non-`clash`ing
  conclusion), so a step produces `Lm` at most once;
* **cons≥1** — any conclusion that can produce `Lm` matches it and the rule
  consumes `Lprev` (the lineage premise), so a producing step consumes `Lprev`.

Together: `linProduces Lₘ ≤ 1 ≤ linConsumes Lₚᵣₑᵥ` when producing, `0 ≤ …`
otherwise.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- If `f x = b` forces `p x`, the image-count of `b` is bounded by the count of
`p`-elements.  (Used for `prod≤1`: a conclusion evaluating to `Lm` is
non-`clash`ing, and there is at most one such.) -/
private theorem count_map_le_countP {α β : Type*} [DecidableEq β] (f : α → β) (b : β)
    (p : α → Bool) (l : List α) (h : ∀ x ∈ l, f x = b → p x = true) :
    (l.map f).count b ≤ l.countP p := by
  rw [List.count_eq_countP, List.countP_map]
  apply List.countP_mono_left
  intro x hx hfb
  exact h x hx (by simpa [Function.comp] using hfb)

/-- One lineage link, as a registry check: at most one conclusion can produce
`Lm` (`prod≤1`), and any such conclusion matches `Lm` while the rule consumes the
lineage premise `Lprev` (`cover`/`cons≥1`).  Decidable; `Lprev`'s linearity is a
separate hypothesis of the soundness lemma (as for `actionConsumesFactCheckU`). -/
def lineageCoverCheck (registry : GRuleRegistry Sig) (Lm Lprev : GFactPattern Sig) : Bool :=
  registry.theory.syntacticMatching &&
  (List.range registry.rules.length).all fun k =>
    match registry.rules[k]? with
    | none => true
    | some lr =>
      decide ((lr.rule.conclusions.filter fun fp => !fp.clash Lm).length ≤ 1) &&
      lr.rule.conclusions.all fun fp =>
        fp.clash Lm ||
        (match matchFactPat fp Lm [] with
         | none => false
         | some σ =>
           lr.rule.premises.any fun gp =>
             gp.metas.all (· ∈ fp.metas) && decide (gp.subst σ.toSubst = Lprev))

/-- **Per-step lineage cover.**  From the decidable `lineageCoverCheck`, every
step produces `Lm` no more often than it consumes the linear lineage fact
`Lprev` — the hypothesis `produced_le_consumed_of_cover`/`uniquelyProduced_link`
need at each link. -/
theorem linProduces_le_linConsumes_of_lineageCover (registry : GRuleRegistry Sig)
    {Lm Lprev : GFactPattern Sig} (hlinPrev : Lprev.isLinear = true)
    (hchk : lineageCoverCheck registry Lm Lprev = true) (qv : Sig.TermValuation)
    {ra : GStep Sig} (hmem : ra.lawfulRule ∈ registry.rules)
    (htheory : ra.theory = registry.theory) :
    ra.linProduces (Lm.eval qv) ≤ ra.linConsumes (Lprev.eval qv) := by
  rw [lineageCoverCheck, Bool.and_eq_true] at hchk
  obtain ⟨hsyn, hchk⟩ := hchk
  have hsynStep : ra.theory.syntacticMatching = true := by
    rw [htheory]
    exact hsyn
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hmem
  have hcj := (List.all_eq_true.mp hchk) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  rw [Bool.and_eq_true] at hcj
  obtain ⟨hprod1, hcover⟩ := hcj
  have hprod1' : (ra.lawfulRule.rule.conclusions.filter fun fp => !fp.clash Lm).length ≤ 1 :=
    of_decide_eq_true hprod1
  -- prod ≤ 1
  have hp1 : ra.linProduces (Lm.eval qv) ≤ 1 := by
    have hb1 : ra.linProduces (Lm.eval qv)
        ≤ (ra.lawfulRule.rule.conclusions.map (·.eval ra.valuation)).count (Lm.eval qv) := by
      rw [GStep.linProduces]
      refine le_trans (Multiset.count_le_of_le _ (Multiset.filter_le _ _)) ?_
      rw [GStep.conclusion, Multiset.coe_count]
      have hmap :
          ra.lawfulRule.rule.conclusions.map (fun fp => fp.evalT ra.theory ra.valuation) =
            ra.lawfulRule.rule.conclusions.map (fun fp => fp.eval ra.valuation) :=
        List.map_congr_left fun fp _ =>
          GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep fp ra.valuation
      rw [hmap]
    have hb2 : (ra.lawfulRule.rule.conclusions.map (·.eval ra.valuation)).count (Lm.eval qv)
        ≤ (ra.lawfulRule.rule.conclusions.filter fun fp => !fp.clash Lm).length := by
      rw [← List.countP_eq_length_filter]
      refine count_map_le_countP _ _ _ _ (fun fp _ hev => ?_)
      by_contra hc
      simp only [Bool.not_eq_true] at hc
      exact absurd hev (GFactPattern.clash_sound (by simpa using hc) ra.valuation qv)
    omega
  rcases Nat.eq_zero_or_pos (ra.linProduces (Lm.eval qv)) with h0 | hpos
  · omega
  · -- producing step consumes Lprev
    have hmemc : Lm.eval qv ∈ filterLinear ra.conclusion := by
      rw [GStep.linProduces] at hpos; exact Multiset.count_pos.mp hpos
    have hmemc' : Lm.eval qv ∈ ra.conclusion := Multiset.mem_of_mem_filter hmemc
    rw [GStep.mem_conclusion] at hmemc'
    obtain ⟨fp, hfpmem, hev⟩ := hmemc'
    rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep] at hev
    have hcap := (List.all_eq_true.mp hcover) fp hfpmem
    rw [Bool.or_eq_true] at hcap
    rcases hcap with hcl | hmatch
    · exact absurd hev (GFactPattern.clash_sound hcl ra.valuation qv)
    · cases hm : matchFactPat fp Lm [] with
      | none => rw [hm] at hmatch; simp at hmatch
      | some σ =>
        rw [hm, List.any_eq_true] at hmatch
        obtain ⟨gp, hgpmem, hgpcond⟩ := hmatch
        rw [Bool.and_eq_true, decide_eq_true_eq] at hgpcond
        obtain ⟨hgpmetas, hgpsubst⟩ := hgpcond
        have hagree := val_agree_of_matchFact hm hev
        have hcovm : ∀ id ∈ gp.metas, ra.valuation id = (σ.toSubst id).eval qv := by
          intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp hgpmetas id hid))
        have hgeval : gp.eval ra.valuation = Lprev.eval qv := by
          rw [factTarget_eval hcovm, hgpsubst]
        have hmemp : Lprev.eval qv ∈ filterLinear ra.premise :=
          Multiset.mem_filter.mpr ⟨by
            rw [GStep.mem_premise]
            exact ⟨gp, hgpmem, by
              rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep]
              exact hgeval⟩,
            GFactPattern.isPersistent_eval_eq_false hlinPrev qv⟩
        have : 1 ≤ ra.linConsumes (Lprev.eval qv) := by
          rw [GStep.linConsumes]; exact Multiset.count_pos.mpr hmemp
        omega

/-- **One lineage link, decidably.**  If `Lprev` is uniquely produced and the
`lineageCoverCheck` for `(Lm, Lprev)` holds, then `Lm` is uniquely produced.
Chained from `produced_Fr_le_one`, a list of these checks establishes
`uniquelyProduced L_k` for the fact an action consumes — the uniqueness
`chainUniquelyProduced` folds along a chain, no hand-supplied covers. -/
theorem uniquelyProduced_link_check (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {Lm Lprev : GFactPattern Sig} (qv : Sig.TermValuation) (hlinPrev : Lprev.isLinear = true)
    (hchk : lineageCoverCheck registry Lm Lprev = true)
    (hprev : dt.produced (Lprev.eval qv) ≤ 1) :
    dt.produced (Lm.eval qv) ≤ 1 :=
  uniquelyProduced_link htr hprev fun _ra hra =>
    linProduces_le_linConsumes_of_lineageCover registry hlinPrev hchk qv
      (registry.rule_mem_of_mem htr hra)
      ((let ⟨_, hsteps⟩ := htr; hsteps.step_theory _ hra))

end TamaleanCore
