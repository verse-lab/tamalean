import Tamalean.Engine.Proof.Invariants.KuLog
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound

/-!
# Attacker knowledge between facts and actions: the proofs

The soundness of the `kuLog`, `kuFact` and `inLog` reductions, from the facts the registry's
evidence records (`RegistryEvidence.kuLogged_sound`, `kuConcluded_sound`, `inOnlyFromSend_sound`).
Each reads the context through its expansion (`Ctx.expand`), which a realized context realizes on
a valid trace (`Ctx.expand_holds`).
The code they are about is in `KuLog.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

theorem checkKuLogReduction_sound (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId)
    (ctxs : List (Ctx Sig))
    (hred : checkKuLogReduction registry ctx t s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  have hview := Ctx.expand_holds htr henv
  simp only [checkKuLogReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨st, hpre, hKU⟩ := hview _ hmem
  obtain ⟨j, hj, hjs, hconcl, hrule, -⟩ := fact_origin hpre hKU
  -- the producing rule's conclusion pattern is some `KU q`, which it also logs
  obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp hconcl
  cases fp with
  | KU q =>
      have hlog : GActionPattern.KU q ∈ (dt[j]'hj).lawfulRule.rule.actions :=
        E.kuLogged_sound hB _ hrule q hfp
      simp only [evalT_KU, GFact.KU.injEq] at hev
      have hlab : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[j]'hj).label :=
        GStep.mem_label.mpr ⟨_, hlog, by simp [hev]⟩
      set p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
      refine ⟨_, List.mem_singleton_self _, tv, TimeValuation.set iv p j, π, hπ, ?_⟩
      have hfresh : ∀ c ∈ ctx, ∀ u ∈ c.timeMetas, u ≠ p := by
        intro c hc u hu hup
        have := slot_lt_ctxSlotCeil hc hu
        rw [hup] at this
        exact Nat.lt_irrefl _ this
      have hsp : s ≠ p := fun h => by
        have := slot_lt_ctxSlotCeil_expand hmem (s := s) (by simp [Constraint.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ this
      intro c hc
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          evalT_actKU, TimeValuation.set]
        exact ⟨hj, hlab⟩
      · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set, ite_eq_right hsp]
        exact hjs
      · refine (Constraint.holds_congr_iv registry dt tv c ?_).mp (henv c hc)
        intro u hu
        simp [TimeValuation.set, hfresh c hc u hu]
  | _ => simp at hev

/-! ## A step's conclusions are available after it -/

/-- A fact the step at `j` concluded is available after the first `j + 1` steps. -/
theorem avail_after {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {j : Nat} (hj : j < dt.length) {f : GFact Sig}
    (hf : f ∈ (dt[j]'hj).conclusion) :
    ∃ s, GSteps registry initialState (dt.take (j + 1)) s ∧ f ∈ s := by
  obtain ⟨s0, s1, hpre0, htrans⟩ := htr.choose_spec.decompose hj
  refine ⟨s1, ?_, htrans.conclusion_mem hf⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  exact GSteps.ext hpre0 htrans

/-! ## A logged `KU` is reachable right after its step -/

theorem checkKuFactReduction_sound (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (j : TimeMetaId)
    (ctxs : List (Ctx Sig)) (hred : checkKuFactReduction registry ctx t j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  have hview := Ctx.expand_holds htr henv
  simp only [checkKuFactReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  have hobs := hview _ hmem
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU] at hobs
  obtain ⟨hj, hlab⟩ := hobs
  obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hlab
  cases ap with
  | KU q =>
      have hcon : GFactPattern.KU q ∈ (dt[iv j]'hj).lawfulRule.rule.conclusions :=
        E.kuConcluded_sound hB _ (registry.rule_mem_of_traces htr hj) q hap
      simp only [evalT_actKU, GAction.KU.injEq] at hev
      have hconcl : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈
          (dt[iv j]'hj).conclusion :=
        GStep.mem_conclusion.mpr ⟨_, hcon, by simp [hev]⟩
      obtain ⟨st, hst, hin⟩ := avail_after htr hj hconcl
      set p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
      have hfresh : ∀ c ∈ ctx, ∀ u ∈ c.timeMetas, u ≠ p := by
        intro c hc u hu hup
        have := slot_lt_ctxSlotCeil hc hu
        rw [hup] at this
        exact Nat.lt_irrefl _ this
      have hjp : j ≠ p := fun h => by
        have := slot_lt_ctxSlotCeil_expand hmem (s := j) (by simp [Constraint.observed,
          Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ this
      have hjk : j ≠ ⟨ctxSlotCeil ctx + 1⟩ := by
        intro h
        have := slot_lt_ctxSlotCeil_expand hmem (s := j) (by simp [Constraint.observed,
          Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt this)
      have hpk : p ≠ ⟨ctxSlotCeil ctx + 1⟩ := by
        simp [p]
      refine ⟨_, List.mem_singleton_self _, tv, TimeValuation.set iv p (iv j + 1), π, hπ, ?_⟩
      intro c hc
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · refine ⟨st, ?_, by simpa [evalT_KU] using hin⟩
        simpa [TimeValuation.set] using hst
      · simp [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set, hjp]
      · -- `#p` is `#j + 1`: nothing lies strictly between them
        simp only [Constraint.adjacent, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        intro v
        simp only [TimeValuation.set, hjk, hjp, hpk, ↓reduceIte]
        omega
      · refine (Constraint.holds_congr_iv registry dt tv c ?_).mp (henv c hc)
        intro u hu
        simp [TimeValuation.set, hfresh c hc u hu]
  | _ => simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
      GAction.mapTerms] at hev

/-! ## A received message was sent: `In t` comes from the attacker's `isend` -/

theorem checkInLogReduction_sound (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (s : TimeMetaId)
    (ctxs : List (Ctx Sig)) (hred : checkInLogReduction registry ctx t s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  have hview := Ctx.expand_holds htr henv
  simp only [checkInLogReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨st, hpre, hIn⟩ := hview _ hmem
  obtain ⟨j, hj, hjs, hconcl, hrule, -⟩ := fact_origin hpre hIn
  obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp hconcl
  cases fp with
  | In q =>
      -- the step is one of `isend`, `[KU x] --[K x]-> [In x]`, and `q` is its parameter
      have hsend := E.inOnlyFromSend_sound hB _ hrule q hfp
      have hq : q = AttackerRules.x := by
        rw [hsend] at hfp
        simpa [AttackerRules.isend] using hfp
      have hK : GActionPattern.K q ∈ (dt[j]'hj).lawfulRule.rule.actions := by
        rw [hsend, hq]
        simp [AttackerRules.isend]
      have hKU : GFactPattern.KU q ∈ (dt[j]'hj).lawfulRule.rule.premises := by
        rw [hsend, hq]
        simp [AttackerRules.isend]
      simp only [evalT_In, GFact.In.injEq] at hev
      have hlab : GAction.K (registry.theory.normTerm (t.eval tv)) ∈ (dt[j]'hj).label :=
        GStep.mem_label.mpr ⟨_, hK, by
          simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
            GAction.mapTerms, hev]⟩
      have hprem : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[j]'hj).premise :=
        GStep.mem_premise.mpr ⟨_, hKU, by simp [evalT_KU, hev]⟩
      have htr' := htr
      obtain ⟨_final, hsteps⟩ := htr'
      obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hj
      have hKUin := htrans.premise_avail _ hprem
      set p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
      have hfresh : ∀ c ∈ ctx, ∀ u ∈ c.timeMetas, u ≠ p := by
        intro c hc u hu hup
        have := slot_lt_ctxSlotCeil hc hu
        rw [hup] at this
        exact Nat.lt_irrefl _ this
      have hsp : s ≠ p := fun h => by
        have := slot_lt_ctxSlotCeil_expand hmem (s := s) (by simp [Constraint.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ this
      refine ⟨_, List.mem_singleton_self _, tv, TimeValuation.set iv p j, π, hπ, ?_⟩
      intro c hc
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | rfl | hc
      · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set]
        exact ⟨hj, by simpa [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
          GAction.mapTerms] using hlab⟩
      · refine ⟨s0, ?_, by simpa [evalT_KU] using hKUin⟩
        simpa [TimeValuation.set] using hpre0
      · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set, ite_eq_right hsp]
        exact hjs
      · refine (Constraint.holds_congr_iv registry dt tv c ?_).mp (henv c hc)
        intro u hu
        simp [TimeValuation.set, hfresh c hc u hu]
  | _ => simp at hev

end Tamalean.Core.Refutation.Checker
