import TamaleanCore.CertCheck

/-!
# Soundness of the certificate checker

`checkActionCert … cert = true → (the property holds)`.  The proof recurses on a
*fuel* bound for the certificate depth (so the certificate stays a plain
parameter — no well-founded recursion).  At each producing step the registry
conclusion either `clash`es the query (refuted by `clash_sound`) or is covered
by a certificate source whose `emit`/`chase` obligation is discharged by the
`Bridge` lemmas (the `chase` case recursing at lower fuel).  Per-node reasoning
mirrors `checkFactQuery_sound`; only the source is now obtained from the
certificate's coverage rather than an all-rules scan.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- Certificate depth
-- ============================================================================

mutual
def FactSource.depth : FactSource Sig → Nat
  | .emit _ _ => 0
  | .chase _ _ _ sub => 1 + FactSource.depthMax sub
def FactSource.depthMax : List (FactSource Sig) → Nat
  | [] => 0
  | s :: ss => max s.depth (FactSource.depthMax ss)
end

def factCertDepth (cert : FactCert Sig) : Nat := FactSource.depthMax cert

def ActionSource.depth : ActionSource Sig → Nat
  | .emit _ _ => 0
  | .chase _ _ _ sub => 1 + factCertDepth sub

-- ============================================================================
-- Bookkeeping lemmas
-- ============================================================================

theorem FactSource.depth_le_depthMax {s : FactSource Sig} :
    ∀ {cert : List (FactSource Sig)}, s ∈ cert → s.depth ≤ FactSource.depthMax cert := by
  intro cert hm
  induction cert with
  | nil => simp at hm
  | cons a as ih =>
    simp only [FactSource.depthMax]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact le_max_left _ _
    · exact le_trans (ih hm') (le_max_right _ _)

theorem checkFactSourceList_mem (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) {cert : List (FactSource Sig)} {s : FactSource Sig}
    (h : checkFactSourceList registry C F cert = true) (hm : s ∈ cert) :
    checkFactSource registry C F s = true := by
  induction cert with
  | nil => simp at hm
  | cons a as ih =>
    rw [checkFactSourceList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact ih h.2 hm'

-- ============================================================================
-- Fact-certificate soundness (recursion on the fuel bound)
-- ============================================================================

theorem checkFactCert_sound (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) :
    ∀ (cert : FactCert Sig) (F : GFactPattern Sig),
      factCertDepth cert ≤ fuel → checkFactCert registry C F cert = true →
      ∀ {dt : GDetailedTrace Sig} (_htr : registry.DetailedTraces dt)
        (qv : Sig.TermValuation) {i : Nat} {s₁ : GState Sig},
        GSteps registry initialState (dt.take i) s₁ → F.eval qv ∈ s₁ →
        ∃ k, k < i ∧ dt.actionAtIdx (C.eval qv) k := by
  intro cert F hd hchk dt htr qv i s₁ hpre hf
  obtain ⟨j, hjlen, hji, hc, hrule, _hside⟩ := fact_origin hpre hf
  rw [GStep.mem_conclusion] at hc
  obtain ⟨fp', hfp', hcev⟩ := hc
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hchk' := Bool.and_eq_true_iff.mp (by simpa only [checkFactCert] using hchk)
  obtain ⟨hcovFull, hlist⟩ := hchk'
  have hcov' := Bool.and_eq_true_iff.mp (by simpa only [factCoverage] using hcovFull)
  obtain ⟨hsyn, hcov⟩ := hcov'
  have htheory := registry.step_theory htr hjlen
  have hsynStep : dt[j].theory.syntacticMatching = true := by
    rw [htheory]
    exact hsyn
  rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep] at hcev
  have hcj := (List.all_eq_true.mp hcov) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcfp := (List.all_eq_true.mp hcj) fp' hfp'
  rw [Bool.or_eq_true] at hcfp
  rcases hcfp with hclash | hmatch
  · exact absurd hcev (GFactPattern.clash_sound hclash dt[j].valuation qv)
  · rw [Bool.and_eq_true] at hmatch
    obtain ⟨_, hcovered⟩ := hmatch
    rw [List.any_eq_true] at hcovered
    obtain ⟨s, hsmem, hscov⟩ := hcovered
    have hsvalid := checkFactSourceList_mem registry C F hlist hsmem
    cases s with
    | emit ix src =>
      rw [FactSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkFactSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchFactPat fp' F [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true] at hsvalid
        obtain ⟨_, hemit⟩ := hsvalid
        rw [emitsC, List.any_eq_true] at hemit
        obtain ⟨a2, ha2mem, ha2cond⟩ := hemit
        rw [Bool.and_eq_true] at ha2cond
        obtain ⟨ha2metas, ha2subst⟩ := ha2cond
        have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
        have hagree := val_agree_of_matchFact hm hcev
        have hcovm : ∀ id ∈ a2.metas, dt[j].valuation id = (σ.toSubst id).eval qv := by
          intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
        refine ⟨j, hji, GDetailedTrace.actionAtIdx_intro hjlen ?_⟩
        rw [GStep.mem_label]
        exact ⟨a2, ha2mem, by
          rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep,
            actionTarget_eval hcovm, hsubstEq]⟩
    | chase ix src premise sub =>
      rw [FactSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkFactSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchFactPat fp' F [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsvalid
        obtain ⟨⟨⟨_, hpremmem⟩, hsubcov⟩, hsublist⟩ := hsvalid
        have hdsub : 1 + factCertDepth sub ≤ fuel :=
          le_trans (FactSource.depth_le_depthMax (cert := cert) hsmem) hd
        obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
        have hjtake : j < (dt.take i).length := by simp only [List.length_take]; omega
        obtain ⟨t₁, t₂, hprej, htj⟩ := hpre.decompose hjtake
        rw [List.getElem_take] at htj
        have hmin : min j i = j := by omega
        rw [List.take_take, hmin] at hprej
        -- The extended valuation `qv'`: `qv` below the fresh offset, the
        -- producing step's values at the renamed fresh metas above it.
        -- The fact query is unchanged below the offset, so the producing
        -- conclusion still matches it under `qv'`.
        have hFqv : fp'.eval dt[j].valuation
            = F.eval (freshVal (freshOffset F C) qv dt[j].valuation) := by
          rw [hcev]; exact (GFactPattern.eval_freshVal (off := freshOffset F C)
            (Nat.le_max_left _ _)).symm
        have hagree := val_agree_of_matchFact hm hFqv
        -- Bridge: the chased premise under `qv'` is the actual trace premise.
        have hbridge : (chaseFactQuery C F σ premise).eval
            (freshVal (freshOffset F C) qv dt[j].valuation) = premise.eval dt[j].valuation :=
          toSubstOffset_eval σ (freshOffset F C) qv dt[j].valuation premise
            (fun id _ hsome => hagree id (matchFactPat_dom hm id hsome))
        have hmemprem : premise.eval dt[j].valuation ∈ dt[j].premise := by
          rw [GStep.mem_premise]
          exact ⟨premise, of_decide_eq_true hpremmem,
            GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep _ _⟩
        have hmemt1 : (chaseFactQuery C F σ premise).eval
            (freshVal (freshOffset F C) qv dt[j].valuation) ∈ t₁ := by
          rw [hbridge]; exact htj.premise_avail _ hmemprem
        have hsubchk : checkFactCert registry C (chaseFactQuery C F σ premise) sub = true := by
          rw [checkFactCert, Bool.and_eq_true]; exact ⟨hsubcov, hsublist⟩
        obtain ⟨k, hki, hk⟩ := checkFactCert_sound registry C n sub (chaseFactQuery C F σ premise)
          (by omega) hsubchk htr (freshVal (freshOffset F C) qv dt[j].valuation) hprej hmemt1
        -- the witness `k < j < i`; `C`'s metas lie below the offset, so its value is the same.
        exact ⟨k, Nat.lt_trans hki hji, by rwa [GActionPattern.eval_freshVal
          (off := freshOffset F C) (Nat.le_max_right _ _)] at hk⟩
  termination_by fuel

-- ============================================================================
-- Top-level (antecedent action) soundness
-- ============================================================================

theorem checkActionCert_sound (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) (cert : ActionCert Sig)
    (hchk : checkActionCert registry C Q cert = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (Q.eval qv) i) :
    ∃ k, k ≤ i ∧ dt.actionAtIdx (C.eval qv) k ∧
      (cert.all ActionSource.isChase = true → k < i) := by
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  rw [GStep.mem_label] at hL
  obtain ⟨ap', hap', haev⟩ := hL
  obtain ⟨jdx, hjdxlt, hjdxeq⟩ := List.mem_iff_getElem.mp hrule
  have hchk' := Bool.and_eq_true_iff.mp (by simpa only [checkActionCert] using hchk)
  obtain ⟨hcovFull, hlist⟩ := hchk'
  have hcov' := Bool.and_eq_true_iff.mp (by simpa only [actionCoverage] using hcovFull)
  obtain ⟨hsyn, hcov⟩ := hcov'
  have htheory := registry.step_theory htr hi
  have hsynStep : dt[i].theory.syntacticMatching = true := by
    rw [htheory]
    exact hsyn
  rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep] at haev
  have hcj := (List.all_eq_true.mp hcov) jdx (List.mem_range.mpr hjdxlt)
  simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hcj
  have hcap := (List.all_eq_true.mp hcj) ap' hap'
  rw [Bool.or_eq_true] at hcap
  rcases hcap with hclash | hmatch
  · exact absurd haev (GActionPattern.clash_sound hclash dt[i].valuation qv)
  · rw [Bool.and_eq_true] at hmatch
    obtain ⟨_, hcovered⟩ := hmatch
    rw [List.any_eq_true] at hcovered
    obtain ⟨s, hsmem, hscov⟩ := hcovered
    have hsvalid := (List.all_eq_true.mp hlist) s hsmem
    cases s with
    | emit ix src =>
      rw [ActionSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkActionSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchActionPat ap' Q [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true] at hsvalid
        obtain ⟨_, hemit⟩ := hsvalid
        rw [emitsC, List.any_eq_true] at hemit
        obtain ⟨a2, ha2mem, ha2cond⟩ := hemit
        rw [Bool.and_eq_true] at ha2cond
        obtain ⟨ha2metas, ha2subst⟩ := ha2cond
        have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
        have hagree := val_agree_of_matchAction hm haev
        have hcovm : ∀ id ∈ a2.metas, dt[i].valuation id = (σ.toSubst id).eval qv := by
          intro id hid; exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
        refine ⟨i, le_refl i, GDetailedTrace.actionAtIdx_intro hi ?_,
          fun h => absurd (List.all_eq_true.mp h _ hsmem) (by simp [ActionSource.isChase])⟩
        rw [GStep.mem_label]
        exact ⟨a2, ha2mem, by
          rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep,
            actionTarget_eval hcovm, hsubstEq]⟩
    | chase ix src premise sub =>
      rw [ActionSource.covers, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hscov
      obtain ⟨hix, hsrc⟩ := hscov; subst ix; subst src
      rw [checkActionSource] at hsvalid
      simp only [List.getElem?_eq_getElem hjdxlt, hjdxeq] at hsvalid
      cases hm : matchActionPat ap' Q [] with
      | none => rw [hm] at hsvalid; simp at hsvalid
      | some σ =>
        rw [hm, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsvalid
        obtain ⟨⟨⟨_, hpremmem⟩, hsubcov⟩, hsublist⟩ := hsvalid
        -- The extended valuation, with offset above the antecedent query `Q`
        -- and the consequent `C` (the offset used by `chaseFactQueryA`).
        have hQqv : ap'.eval dt[i].valuation
            = Q.eval (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv dt[i].valuation) := by
          rw [haev]; exact (GActionPattern.eval_freshVal
            (off := max (metaCeil Q.metas) (metaCeil C.metas)) (Nat.le_max_left _ _)).symm
        have hagree := val_agree_of_matchAction hm hQqv
        have hbridge : (chaseFactQueryA C Q σ premise).eval
            (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv dt[i].valuation)
            = premise.eval dt[i].valuation :=
          toSubstOffset_eval σ (max (metaCeil Q.metas) (metaCeil C.metas)) qv dt[i].valuation premise
            (fun id _ hsome => hagree id (matchActionPat_dom hm id hsome))
        have hmemprem : premise.eval dt[i].valuation ∈ dt[i].premise := by
          rw [GStep.mem_premise]
          exact ⟨premise, of_decide_eq_true hpremmem,
            GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynStep _ _⟩
        have hmems1 : (chaseFactQueryA C Q σ premise).eval
            (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv dt[i].valuation) ∈ s₁ := by
          rw [hbridge]; exact hprem _ hmemprem
        have hsubchk : checkFactCert registry C (chaseFactQueryA C Q σ premise) sub = true := by
          rw [checkFactCert, Bool.and_eq_true]; exact ⟨hsubcov, hsublist⟩
        obtain ⟨k, hki, hk⟩ := checkFactCert_sound registry C (factCertDepth sub) sub
          (chaseFactQueryA C Q σ premise) (le_refl _) hsubchk htr
          (freshVal (max (metaCeil Q.metas) (metaCeil C.metas)) qv dt[i].valuation) hpre hmems1
        exact ⟨k, Nat.le_of_lt hki, by rwa [GActionPattern.eval_freshVal
          (off := max (metaCeil Q.metas) (metaCeil C.metas)) (Nat.le_max_right _ _)] at hk,
          fun _ => hki⟩

end TamaleanCore
