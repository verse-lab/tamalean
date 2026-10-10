import Tamalean.Core.Proof.Checker.RefutationCheckerExtends
import Tamalean.Core.Proof.Checker.KdChainsSound
import Tamalean.Core.Proof.Sources.SourceSetsExtends

/-!
# The checker's reductions, in the extending form: new slots, metavariables and nodes

The reductions whose cases name what the context does not: a witness slot (`openExistsAction`,
`openExistsFormula`, `kuLog`, `kuFact`, `inLog`), a witness metavariable (`openExistsMsg`), the
hidden parameters of a consuming step (`consumes`), the metavariables of a variant (`variants`),
and a node, with its premises exploited (`actionOrigin`, `actionOriginAt`, `solveAction`,
`producer`, `producerAt`, `solvePremise`, and `kdSource`, `kdChainStep`, `chainStep` of
`KdChainsSound.lean`).
Each takes its new slots and metavariables from the context's ceilings up, so the valuations of
the case extend the context's there and agree with them below.

A case of `producer` read from a refinement holds as the refinement's certificate says: in the
extending form when the refinement is certified so (`SourceRefinement.ExtendsOn`).

The one case of `substitute` holds under the context's valuations, and has the context's ceilings
at least: the substituted metavariable stays in the defining equation (`substitute_ceil`).

The one case of `solveFor` holds under the context's valuations too, but it drops the equation it
solves: a metavariable that occurs nowhere else leaves the context with it, and the case then
has a lower term ceiling.  It is in the extending form when it has the context's term ceiling at
least (`solveFor_extends`).

`checkReduction_caseExtendsOn` is the dispatch over every reduction of `checkReduction`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

section New

variable {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
  {ctxs : List (Ctx Sig)} {tv : Sig.TermValuation} {iv : TimeValuation}

/-! ## A witness slot -/

/-- **`openExistsAction`, extending the valuation**: the witness of `∃ #i. A @ #i` at the new
slot. -/
theorem openExistsAction_extends {phi : NNFFormula Sig}
    (hred : checkOpenExistsAction ctx phi = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkOpenExistsAction] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula phi ∈ ctx := by simpa using hm
  cases phi with
  | exT bound body =>
      cases body with
      | atom polarity atom =>
          cases polarity with
          | false => simp at hred
          | true =>
              cases atom with
              | action A bodySlot =>
                  simp only at hred
                  split_ifs at hred with hslot
                  simp only [Option.some.injEq] at hred
                  subst hred
                  subst bodySlot
                  obtain ⟨k, hk⟩ : ∃ k, dt.actionAtIdx (A.evalT registry.theory tv) k := by
                    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                      TimeValuation.set] using henv _ hm'
                  refine ⟨_, List.mem_singleton_self _,
                    .cons_agree henv (fun _ _ => rfl) (set_ceil_agree ctx iv k) ?_⟩
                  simpa [Constraint.observed, Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT, TimeValuation.set] using hk
              | tLt _ _ | tEq _ _ | mEq _ _ => simp at hred
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp at hred
  | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ => simp at hred

/-- **Opening a time existential whole, extending the valuation**: its body, with the bound slot
renamed to the new one, which takes the witness. -/
theorem openExistsGeneral_extends {bound : TimeMetaId} {body : NNFFormula Sig}
    (hm : Constraint.formula (.exT bound body) ∈ ctx)
    (h : openExistsGeneral ctx bound body = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [openExistsGeneral] at h
  split_ifs at h with hcap
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨k, hk⟩ : ∃ k, body.evalT registry.theory dt tv (iv.set bound k) := henv _ hm
  refine ⟨_, List.mem_singleton_self _,
    .cons_agree henv (fun _ _ => rfl) (set_ceil_agree ctx iv k) ?_⟩
  show (body.subst (fun y => .metaVar y)
    (fun j => if j = bound then ⟨ctxSlotCeil ctx⟩ else j)).evalT registry.theory dt tv
      (iv.set ⟨ctxSlotCeil ctx⟩ k)
  rw [NNFFormula.evalT_subst registry.theory dt body _ _ tv _ hcap]
  rw [NNFFormula.evalT_normalizeTv] at hk
  refine (NNFFormula.evalT_congr_free registry.theory dt body (fun _ _ => rfl) ?_).mpr hk
  intro j hj
  by_cases hjb : j = bound
  · subst hjb
    simp [TimeValuation.set]
  · have hfree : j ∈ (NNFFormula.exT bound body).freeTimeMetas := by
      simp [NNFFormula.freeTimeMetas, hj, hjb]
    have hlt := slot_lt_ctxSlotCeil hm (NNFFormula.mem_timeMetas_of_free _ hfree)
    rw [ite_eq_right hjb, set_ceil_agree ctx iv k j hlt]
    simp [TimeValuation.set, hjb]

/-- **`openExistsFormula`, extending the valuation**: the witness of `∃ #i. ψ` at the new slot;
the atoms of a conjunction one by one, any other body whole. -/
theorem openExistsFormula_extends {phi : NNFFormula Sig}
    (hred : checkOpenExistsFormula ctx phi = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkOpenExistsFormula] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula phi ∈ ctx := by simpa using hm
  cases phi with
  | exT bound body =>
    have hred' : (match conjSignedAtoms body with
        | some atoms =>
            some [atoms.map (fun sa =>
              Constraint.formula (.atom sa.1
                (sa.2.renameSlot bound ⟨ctxSlotCeil ctx⟩))) ++ ctx]
        | none => openExistsGeneral ctx bound body) = some ctxs := hred
    cases hatoms : conjSignedAtoms body with
    | none =>
      rw [hatoms] at hred'
      exact openExistsGeneral_extends hm' hred' henv
    | some atoms =>
      rw [hatoms] at hred'
      simp only [Option.some.injEq] at hred'
      subst hred'
      obtain ⟨k, hk⟩ : ∃ k, body.evalT registry.theory dt tv (iv.set bound k) := henv _ hm'
      refine ⟨_, List.mem_singleton_self _,
        .append_agree henv (fun _ _ => rfl) (set_ceil_agree ctx iv k) fun c hc => ?_⟩
      obtain ⟨⟨b, a⟩, hsamem, rfl⟩ := List.mem_map.mp hc
      have hbase := conjSignedAtoms_sound registry.theory hatoms hk _ hsamem
      have hdst :
          iv.set ⟨ctxSlotCeil ctx⟩ k ⟨ctxSlotCeil ctx⟩ = TimeValuation.set iv bound k bound := by
        simp [TimeValuation.set]
      have hagree : ∀ s ∈ a.toTrace.timeMetas, s ≠ bound →
          iv.set ⟨ctxSlotCeil ctx⟩ k s = TimeValuation.set iv bound k s := by
        intro s hs hsb
        have hlt : s.val < ctxSlotCeil ctx := by
          apply slot_lt_ctxSlotCeil hm'
          show s ∈ (NNFFormula.exT bound body).timeMetas
          simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using
            conjSignedAtoms_timeMetas hatoms _ hsamem s hs
        rw [set_ceil_agree ctx iv k s hlt]
        simp [TimeValuation.set, hsb]
      have hEq := FormulaAtom.renameSlot_evalT registry.theory (dt := dt) (tv := tv) a hdst hagree
      show (NNFFormula.atom b (a.renameSlot bound ⟨ctxSlotCeil ctx⟩)).evalT
        registry.theory dt tv (iv.set ⟨ctxSlotCeil ctx⟩ k)
      cases b
      · simp only [NNFFormula.evalT, hEq]
        exact hbase
      · simp only [NNFFormula.evalT, hEq]
        exact hbase
  | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ => simp at hred

/-- **`kuLog`, extending the valuation**: the step that concluded the reachable `KU t` logged it,
at the new slot. -/
theorem kuLog_extends [E : RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (hred : checkKuLogReduction registry ctx t s = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkKuLogReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨st, hpre, hKU⟩ := hview _ hmem
  obtain ⟨j, hj, hjs, hconcl, hrule, -⟩ := fact_origin hpre hKU
  obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp hconcl
  cases fp with
  | KU q =>
      have hlog : GActionPattern.KU q ∈ (dt[j]'hj).lawfulRule.rule.actions :=
        E.kuLogged_sound hB _ hrule q hfp
      simp only [evalT_KU, GFact.KU.injEq] at hev
      have hlab : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[j]'hj).label :=
        GStep.mem_label.mpr ⟨_, hlog, by simp [hev]⟩
      have hsp : s ≠ ⟨ctxSlotCeil ctx⟩ := fun h => by
        have := slot_lt_ctxSlotCeil_expand hmem (s := s) (by simp [Constraint.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ this
      refine ⟨_, List.mem_singleton_self _,
        .append_agree henv (fun _ _ => rfl) (set_ceil_agree ctx iv j) fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          evalT_actKU, TimeValuation.set]
        exact ⟨hj, hlab⟩
      · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set, ite_eq_right hsp]
        exact hjs
  | _ => simp at hev

/-- **`kuFact`, extending the valuation**: a logged `KU t` is reachable right after its step, at
the new slot. -/
theorem kuFact_extends [E : RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (hred : checkKuFactReduction registry ctx t j = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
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
      have hjslot : j.val < ctxSlotCeil ctx :=
        slot_lt_ctxSlotCeil_expand hmem (s := j) (by simp [Constraint.observed,
          Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.timeMetas])
      have hjp : j ≠ ⟨ctxSlotCeil ctx⟩ := fun h => by
        rw [h] at hjslot
        exact Nat.lt_irrefl _ hjslot
      have hjk : j ≠ ⟨ctxSlotCeil ctx + 1⟩ := by
        intro h
        rw [h] at hjslot
        exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt hjslot)
      have hpk : (⟨ctxSlotCeil ctx⟩ : TimeMetaId) ≠ ⟨ctxSlotCeil ctx + 1⟩ := by
        simp
      refine ⟨_, List.mem_singleton_self _, .append_agree henv (fun _ _ => rfl)
        (set_ceil_agree ctx iv (iv j + 1)) fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · refine ⟨st, ?_, by simpa [evalT_KU] using hin⟩
        simpa [TimeValuation.set] using hst
      · simp [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set, hjp]
      · simp only [Constraint.adjacent, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        intro v
        simp only [TimeValuation.set, hjk, hjp, hpk, ↓reduceIte]
        omega
  | _ => simp [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
      GAction.mapTerms] at hev

/-- **`inLog`, extending the valuation**: the step that sent the received `In t` is the
attacker's `isend`, at the new slot. -/
theorem inLog_extends [E : RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    {t : Sig.GTermPattern} {s : TimeMetaId}
    (hred : checkInLogReduction registry ctx t s = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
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
      have hsp : s ≠ ⟨ctxSlotCeil ctx⟩ := fun h => by
        have := slot_lt_ctxSlotCeil_expand hmem (s := s) (by simp [Constraint.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ this
      refine ⟨_, List.mem_singleton_self _,
        .append_agree henv (fun _ _ => rfl) (set_ceil_agree ctx iv j) fun c hc => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set]
        exact ⟨hj, by simpa [GActionPattern.evalT, GTheory.normAction_eq, GActionPattern.eval,
          GAction.mapTerms] using hlab⟩
      · refine ⟨s0, ?_, by simpa [evalT_KU] using hKUin⟩
        simpa [TimeValuation.set] using hpre0
      · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          TimeValuation.set, ite_eq_right hsp]
        exact hjs
  | _ => simp at hev

/-! ## A witness metavariable -/

/-- **`openExistsMsg`, extending the valuation**: the witness of `∃ x. ψ` at the new
metavariable. -/
theorem openExistsMsg_extends {φ : NNFFormula Sig}
    (hred : checkOpenExistsMsg ctx φ = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkOpenExistsMsg] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula φ ∈ ctx := by simpa using hm
  cases φ with
  | exM s x body =>
      simp only at hred
      split_ifs at hred with hcap
      simp only [Option.some.injEq] at hred
      subst hred
      obtain ⟨t, hs, hbody⟩ : ∃ t, s.ok (registry.theory.normTerm t) ∧
          body.evalT registry.theory dt
            (TermValuation.set tv x (registry.theory.normTerm t)) iv := henv _ hm'
      set k : TermMetaId := ⟨ctxTermCeil ctx⟩ with hkdef
      set v := registry.theory.normTerm t with hvdef
      have hk : ∀ c ∈ ctx, ∀ y ∈ c.termMetas, y ≠ k := by
        intro c hc y hy hyk
        have := le_ctxTermCeil_of_mem hc hy
        rw [hyk] at this
        exact Nat.lt_irrefl _ this
      have hagree : ∀ m : TermMetaId, m.val < ctxTermCeil ctx →
          TermValuation.set tv k v m = tv m := by
        intro m hm
        have hmk : m ≠ k := fun h => by
          rw [h] at hm
          exact Nat.lt_irrefl _ hm
        simp [TermValuation.set, hmk]
      refine ⟨_, List.mem_singleton_self _,
        .append_agree henv hagree (fun _ _ => rfl) fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · show (body.subst (openMsgSubst x k) id).evalT registry.theory dt
          (TermValuation.set tv k v) iv
        rw [NNFFormula.evalT_subst _ _ body _ _ _ _ hcap]
        rw [NNFFormula.evalT_normalizeTv] at hbody
        refine (NNFFormula.evalT_congr_free _ dt body ?_ (fun _ _ => rfl)).mpr hbody
        intro y hy
        by_cases hyx : y = x
        · subst hyx
          simp [openMsgSubst, TermValuation.set]
        · have hfree : y ∈ (NNFFormula.exM s x body).freeTermMetas := by
            simp [NNFFormula.freeTermMetas, hy, hyx]
          have hyk := hk _ hm' y (NNFFormula.mem_termMetas_of_free _ hfree)
          simp [openMsgSubst, TermValuation.set, hyx, hyk]
      · cases s with
        | msg => simp [sortConditions] at hc
        | fresh =>
            simp only [sortConditions, List.mem_singleton] at hc
            subst hc
            simpa [Constraint.holds, GTermCondition.evalT, TermValuation.set, hvdef,
              GTheory.normTerm_idempotent, VarSort.ok] using hs
        | pub =>
            simp only [sortConditions, List.mem_singleton] at hc
            subst hc
            simpa [Constraint.holds, GTermCondition.evalT, TermValuation.set, hvdef,
              GTheory.normTerm_idempotent, VarSort.ok] using hs
  | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | allT _ _ | exT _ _ =>
      simp at hred

/-! ## The hidden parameters of a consuming step -/

/-- **`consumes`, extending the valuation**: an `Fr` premise as the linear premise of the observed
step; any other fact in the state before it, under the valuation extended by the step's values
above the offset (the bridge reads them normalized, and a constraint holds as it does under the
normal forms of its valuation, `Constraint.holds_normalizeTv`). -/
theorem consumes_extends (htr : registry.DetailedTraces dt) {A : GActionPattern Sig}
    {L : GFactPattern Sig} {off : Nat}
    (hred : checkConsumesReduction registry ctx A L off = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  -- the state-facing branch, for every fact but `Fr`
  have hstate : ∀ L : GFactPattern Sig,
      checkConsumesStateReduction registry ctx A L off = some ctxs →
      ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
    intro L hred
    simp only [checkConsumesStateReduction] at hred
    cases hhd : (ctx.expand.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
        | _ => none).head? with
    | none => erw [hhd] at hred; simp at hred
    | some slot =>
      erw [hhd] at hred
      by_cases hcond : (decide (metaCeil A.metas ≤ off)
          && decide (metaCeil L.metas ≤ off)
          && decide (ctxTermCeil ctx ≤ off)
          && actionConsumesFactCheckCS registry A L off) = true
      · simp only [ite_eq_left hcond, Option.some.injEq] at hred
        subst hred
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hoff, _hLoff⟩, hctxoff⟩, hchk⟩ := hcond
        have hobsT : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
          hview _ (observed_slot_mem hhd)
        obtain ⟨s₀, hpre, hLmem⟩ := actionConsumes_stateCS registry hoff hchk htr tv hobsT
        have hnorm : (fun m => registry.theory.normTerm
              (freshVal off tv (dt[iv slot]'hobsT.1).valuation m)) =
            freshVal off (fun m => registry.theory.normTerm (tv m))
              (fun m => registry.theory.normTerm ((dt[iv slot]'hobsT.1).valuation m)) := by
          funext m
          unfold freshVal
          split <;> rfl
        refine ⟨_, List.mem_singleton.mpr rfl, .cons_agree
          (tv' := freshVal off tv (dt[iv slot]'hobsT.1).valuation) henv
          (fun m hm => freshVal_lt (Nat.lt_of_lt_of_le hm hctxoff)) (fun _ _ => rfl) ?_⟩
        rw [Constraint.holds_normalizeTv registry dt _ iv, hnorm]
        exact ⟨s₀, hpre, hLmem⟩
      · simp only [ite_eq_right hcond] at hred
        exact absurd hred (by simp)
  cases L with
  | In t => exact hstate _ hred
  | Out t => exact hstate _ hred
  | KD t => exact hstate _ hred
  | KU t => exact hstate _ hred
  | ProtoFact f ts => exact hstate _ hred
  | Fr nPat =>
      simp only [checkConsumesReduction] at hred
      cases hhd : (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
          | _ => none).head? with
      | none => erw [hhd] at hred; simp at hred
      | some slot =>
        erw [hhd] at hred
        by_cases hcond : (decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckCS registry A (.Fr nPat) off) = true
        · simp only [ite_eq_left hcond, Option.some.injEq] at hred
          subst hred
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hoff, hfrm⟩, hlin⟩, hchk⟩ := hcond
          have hobsT : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
            hview _ (observed_slot_mem hhd)
          have hc := actionConsumesFactCS_sound registry hoff hlin hchk htr tv hobsT
          rw [GFactPattern.evalT_freshVal registry.theory hfrm,
            ← GFactPattern.evalT_normalize_valuation registry.theory (.Fr nPat) tv] at hc
          exact ⟨_, List.mem_singleton.mpr rfl, .cons henv ⟨hobsT.1, hc⟩⟩
        · simp only [ite_eq_right hcond] at hred; exact absurd hred (by simp)

/-! ## The metavariables of a variant -/

/-- **`variants`, extending the valuation**: the table's law gives a variant and values of its
metavariables; the valuation extended by them at the new metavariables, above the context's
ceiling, realizes that variant's case. -/
theorem variants_extends {l r : Sig.GTermPattern}
    (hred : checkVariantsReduction registry ctx l r = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  unfold checkVariantsReduction at hred
  split_ifs at hred with hmem
  simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hmem
  have hdefs := ctxDefs_sound registry henv
  have hlr : registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) := by
    obtain ⟨_, hmem, rfl | rfl⟩ := hmem
    · exact ctxEqPairs_sound registry henv _ hmem
    · exact (ctxEqPairs_sound registry henv _ hmem).symm
  have hres := resolveN_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) l
  dsimp only at hred
  split at hred
  case h_2 => simp at hred
  rename_i f args hl
  split at hred
  case h_2 => simp at hred
  rename_i V hV
  simp only [Option.some.injEq] at hred
  subst hred
  have hVmem := List.mem_of_find?_eq_some hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  obtain ⟨rfl, hlen⟩ := hVf
  have hat := closeUnderDefs_sound registry.theory tv hdefs
    ((ctxDefs registry.theory ctx).length + 1) (IsAtomNorm registry.theory)
    (fun a b h ha => by simpa [IsAtomNorm, h] using ha) (atomMetas_sound registry henv)
  obtain ⟨c, hc, σ, hσ, hmatch, heqs, hn, hresult⟩ :=
    registry.theory.variants_sound V hVmem (args.map fun a => registry.theory.normTerm (a.eval tv))
      (by rw [List.length_map, hlen]) (fun t ht => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp ht
        exact registry.theory.normTerm_idempotent _)
  generalize hk : max (ctxTermCeil ctx) (metaCeil (args.flatMap (·.metas) ++ r.metas)) = k
  have hck : ctxTermCeil ctx ≤ k := hk ▸ Nat.le_max_left _ _
  have hmk : ∀ m ∈ args.flatMap (·.metas) ++ r.metas, m.val < k := fun m hm =>
    hk ▸ Nat.lt_of_lt_of_le (metaCeil_gt hm) (Nat.le_max_right _ _)
  have hak : ∀ a ∈ args, ∀ m ∈ a.metas, m.val < k := fun a ha m hm =>
    hmk m (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, ha, hm⟩))
  have hrk : r.eval (extendVal tv σ k) = r.eval tv := GTermPattern.eval_congr r fun m hm =>
    extendVal_lt (hmk m (List.mem_append_right _ hm))
  have hkey := variantSubst_eval registry.theory hak hσ hmatch
  have hpat : ∀ p ∈ c.patterns, (p.subst (variantSubst registry.theory k c.args args)).eval
      (normVal registry.theory (extendVal tv σ k)) = p.eval σ := fun p hp => by
    rw [GTermPattern.eval_subst]
    exact GTermPattern.eval_congr p fun m hm => hkey m (Variant.metas_of_mem_patterns hp m hm)
  have hpatN : ∀ p ∈ c.patterns, registry.theory.normTerm
      ((p.subst (variantSubst registry.theory k c.args args)).eval (extendVal tv σ k)) =
        registry.theory.normTerm (p.eval σ) := fun p hp => by
    rw [← normTerm_eval_normVal, hpat p hp]
  refine ⟨_, List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by
      rw [variantPruned_false registry.theory hat hn hmatch]; rfl⟩, rfl⟩,
    .append_agree (tv' := extendVal tv σ k) henv
      (fun m hm => extendVal_lt (Nat.lt_of_lt_of_le hm hck)) (fun _ _ => rfl) ?_⟩
  intro cst hcst
  simp only [List.mem_append] at hcst
  rcases hcst with ((hcst | hcst) | hcst) | hcst
  · obtain ⟨⟨a, q⟩, hq, rfl⟩ := List.mem_map.mp hcst
    rw [List.mem_filter, List.zip_map_right] at hq
    obtain ⟨⟨a', p⟩, hap, he⟩ := List.mem_map.mp hq.1
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have ha : a'.eval (extendVal tv σ k) = a'.eval tv :=
      GTermPattern.eval_congr a' fun x hx => extendVal_lt (hak a' (List.of_mem_zip hap).1 x hx)
    rw [eqTerm_holds_iff, ha, hpatN p (Variant.mem_patterns_of_args (List.of_mem_zip hap).2)]
    exact eq_of_mem_zip_of_map_eq₂ _ _ hmatch.symm hap
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcst
    rw [eqTerm_holds_iff, hpatN _ (Variant.mem_patterns_of_eqs he).1,
      hpatN _ (Variant.mem_patterns_of_eqs he).2]
    exact heqs e he
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hcst
    show registry.theory.normTerm (_ : Sig.GTerm) = _
    rw [hpat p (Variant.mem_patterns_of_normal hp)]
    exact hn p hp
  · split at hcst
    · simp at hcst
    · rw [List.mem_singleton] at hcst
      subst hcst
      rw [eqTerm_holds_iff, hpatN _ c.result_mem_patterns, ← hresult, hrk, ← hlr, ← hres, hl,
        GTermPattern.eval_func]
      exact registry.theory.normFunc_congr _ _ _ (by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun a _ => registry.theory.normTerm_idempotent _)

/-! ## A node -/

/-- **`actionOrigin`'s cases, extending the valuation**: the step at the observation's slot fires
a rule with an action that is `A`; its node, from the unification of that action with `A`, holds
under the valuation extended by the step's values at the rule's renamed parameters, and its
premises' exploitation under the time valuation extended at the slots from the context's
ceiling. -/
theorem actionOriginBranches_extends [RegistryEvidence registry]
    (htr : registry.DetailedTraces dt) (hπ : Providers dt π) {A : GActionPattern Sig}
    {slot : TimeMetaId} (hobsmem : Constraint.observed A slot ∈ ctx.expand)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ actionOriginBranches registry ctx A slot,
      CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  have hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) := hview _ hobsmem
  obtain ⟨hi, hL, _hrule, hside, _, _, _⟩ := actionAtIdx_origin htr hobs
  have htheory := registry.step_theory htr hi
  set R₀ := dt[iv slot].lawfulRule with hR₀
  rw [GStep.mem_label] at hL
  obtain ⟨ap, hapmem, haev⟩ := hL
  have haevT : ap.evalT registry.theory dt[iv slot].valuation =
      A.evalT registry.theory tv := by
    simpa [htheory] using haev
  let off := max (metaCeil A.metas) (ctxTermCeil ctx)
  let tv' : Sig.TermValuation := freshVal off tv dt[iv slot].valuation
  have hAfresh : A.evalT registry.theory tv' = A.evalT registry.theory tv := by
    unfold GActionPattern.evalT
    rw [GActionPattern.eval_freshVal (Nat.le_max_left _ _)]
  have hnoclash : registry.theory.clashAction ap A = false := by
    by_contra hcl
    simp only [Bool.not_eq_false] at hcl
    exact registry.theory.clashAction_sound hcl dt[iv slot].valuation tv haevT
  obtain ⟨u, hu, hholds⟩ :=
    unifyAction_sound registry.theory (sortedParams R₀) (haevT.trans hAfresh.symm)
  have hbranch : (withExploit registry (unifiedRuleBody R₀ u off slot) (ctxSlotCeil ctx)
      ++ ctx) ∈ actionOriginBranches registry ctx A slot := by
    rw [actionOriginBranches]
    simp only [List.mem_flatMap]
    refine ⟨R₀, registry.rule_mem_of_traces htr hi, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨ap, hapmem, ?_⟩
    simp only [hnoclash, Bool.false_eq_true, ite_false, hu, Option.map_some]
    rfl
  have htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m := fun m hm =>
    freshVal_lt (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
  have hbody : ∀ c ∈ unifiedRuleBody R₀ u off slot, c.holds registry dt tv' iv π :=
    fun c hc => unifiedRuleBody_holds registry slot tv iv hi rfl htheory hside hholds c hc
  have hslot : slot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil_expand hobsmem (by simp [Constraint.observed, Constraint.timeMetas,
      NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
  have hbodySlots : ∀ c ∈ unifiedRuleBody R₀ u off slot,
      ∀ x ∈ c.timeMetas, x.val < ctxSlotCeil ctx := by
    intro c hc x hx
    rw [unifiedRuleBody_timeMetas hc hx]
    exact hslot
  obtain ⟨iv', hagree, hex⟩ := withExploit_extends registry htr hπ hbody hbodySlots
  exact ⟨_, hbranch, .append_agree henv htv hagree hex⟩

/-- **`actionOrigin`, extending the valuation**: the newest observation of `A`. -/
theorem actionOrigin_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) {A : GActionPattern Sig}
    (hred : checkActionOriginReduction registry ctx A = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkActionOriginReduction] at hred
  cases hhd : (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' s)) => if A' = A then some s else none
      | _ => none).head? with
  | none => erw [hhd] at hred; simp at hred
  | some slot =>
    erw [hhd] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    exact actionOriginBranches_extends htr hπ (observed_slot_mem hhd) henv

/-- **`actionOriginAt`, extending the valuation**: the observation of `A` at the named slot. -/
theorem actionOriginAt_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) {A : GActionPattern Sig} {slot : TimeMetaId}
    (hred : checkActionOriginAtReduction registry ctx A slot = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkActionOriginAtReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  exact actionOriginBranches_extends htr hπ (List.contains_iff_mem.mp hmem) henv

/-- **`solveAction`, extending the valuation**: at a slot with a node, the observed action is one
of the node's, under the context's valuations; at a slot without one, `actionOrigin`'s cases. -/
theorem solveAction_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) {s : TimeMetaId} {A : GActionPattern Sig}
    (hred : checkSolveActionReduction registry ctx s A = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkSolveActionReduction] at hred
  split_ifs at hred with hmem
  have hobsmem := List.contains_iff_mem.mp hmem
  split at hred
  · rename_i n hn
    simp only [Option.some.injEq] at hred
    subst hred
    have hnmem : Constraint.node s n ∈ ctx := mem_nodesAt (List.mem_of_mem_head? hn)
    obtain ⟨h, hrule, hag⟩ := henv _ hnmem
    have hT := registry.step_theory htr h
    obtain ⟨h', hL⟩ : dt.actionAtIdx (A.evalT registry.theory tv) (iv s) := hview _ hobsmem
    obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hL
    have hap' : ap ∈ n.rule.rule.actions := by rw [← hrule]; exact hap
    have hnode : (ap.subst n.σ).evalT registry.theory tv = A.evalT registry.theory tv := by
      rw [node_action registry.theory hag ap (Node.mem_params_of_action hap')]
      rw [hT] at hev
      exact hev
    have hnoclash : registry.theory.clashAction (ap.subst n.σ) A = false := by
      by_contra hcl
      simp only [Bool.not_eq_false] at hcl
      exact registry.theory.clashAction_sound hcl tv tv hnode
    obtain ⟨eqs, heqs⟩ := actionArgEquations_complete_of_evalT_eq registry.theory hnode
    refine ⟨((eqs.filter fun e => e.1 != e.2).map fun e => Constraint.eqTerm e.1 e.2) ++ ctx,
      ?_, .append henv fun c hc => ?_⟩
    · simp only [nodeActionBranches, List.mem_filterMap]
      refine ⟨ap.subst n.σ, List.mem_map.mpr ⟨ap, hap', rfl⟩, ?_⟩
      simp only [hnoclash, Bool.false_eq_true, ite_false, heqs, Option.map_some]
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      exact actionArgEquations_soundT registry.theory heqs hnode e (List.mem_filter.mp he).1
  · simp only [Option.some.injEq] at hred
    subst hred
    exact actionOriginBranches_extends htr hπ hobsmem henv

/-- **A producer's case, extending the valuation**: a step `j` that concludes the fact `F` (under
`tv`) by its conclusion pattern `fp`, and whose side conditions hold, gives the case that a new
slot names the step `j`, with its node from the unification of `fp` with `F` and its premises
exploited, under the valuations extended by the step's values at the rule's renamed parameters
and by the step at the new slot; they agree with the context's below its ceilings.  The cases of
`producer` and of `solvePremise` are these, with an ordering or an edge in front. -/
theorem producerCase_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) (F : GFactPattern Sig)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {j : Nat} (hjlen : j < dt.length) {fp : GFactPattern Sig}
    (hcev : fp.evalT (dt[j]'hjlen).theory (dt[j]'hjlen).valuation =
      F.evalT registry.theory tv)
    (hsidej : (dt[j]'hjlen).sideConditionsHold) :
    registry.theory.clashFact fp F = false ∧
    ∃ u, unifyFact registry.theory (sortedParams (dt[j]'hjlen).lawfulRule) fp F = some u ∧
    ∃ tv' iv', iv' ⟨ctxSlotCeil ctx⟩ = j ∧
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ c ∈ withExploit registry
          (unifiedRuleBody (dt[j]'hjlen).lawfulRule u
            (max (metaCeil F.metas) (ctxTermCeil ctx)) ⟨ctxSlotCeil ctx⟩)
          (ctxSlotCeil ctx + 1) ++ ctx,
        c.holds registry dt tv' iv' π := by
  set R₀ := dt[j].lawfulRule with hR₀
  have htheory := registry.step_theory htr hjlen
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  let tv' : Sig.TermValuation := freshVal off tv dt[j].valuation
  have hFfresh : F.evalT registry.theory tv' = F.evalT registry.theory tv := by
    unfold GFactPattern.evalT
    rw [GFactPattern.eval_freshVal (Nat.le_max_left _ _)]
  have hcevT : fp.evalT registry.theory dt[j].valuation = F.evalT registry.theory tv := by
    simpa [htheory] using hcev
  have hnoclash : registry.theory.clashFact fp F = false := by
    by_contra hcl
    simp only [Bool.not_eq_false] at hcl
    exact registry.theory.clashFact_sound hcl dt[j].valuation tv hcevT
  obtain ⟨u, hu, hholds⟩ :=
    unifyFact_sound registry.theory (sortedParams R₀) (hcevT.trans hFfresh.symm)
  have htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m := fun m hm =>
    freshVal_lt (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
  have hivold := set_ceil_agree ctx iv j
  have hivp : iv.set p j p = j := by simp [TimeValuation.set]
  have hall : ∀ c ∈ unifiedRuleBody R₀ u off p ++ ctx,
      c.holds registry dt tv' (iv.set p j) π := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact unifiedRuleBody_holds registry p tv (iv.set p j) hjlen hivp htheory hsidej hholds c hc
    · exact holds_of_agree htv hivold hc (henv c hc)
  have hslots : ∀ c ∈ unifiedRuleBody R₀ u off p,
      ∀ x ∈ c.timeMetas, x.val < ctxSlotCeil ctx + 1 := by
    intro c hc x hx
    rw [unifiedRuleBody_timeMetas hc hx]
    exact Nat.lt_succ_self _
  obtain ⟨iv'', hagree, hex⟩ := withExploit_extends registry htr hπ
    (fun c hc => hall c (List.mem_append_left _ hc)) hslots
  refine ⟨hnoclash, u, hu, tv', iv'', by rw [hagree p (Nat.lt_succ_self _)]; exact hivp, htv,
    fun x hx => by rw [hagree x (by omega)]; exact hivold x hx, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · exact hex c hc
  · exact (Constraint.holds_congr_iv registry dt tv' c fun x hx =>
      hagree x (Nat.lt_succ_of_lt (slot_lt_ctxSlotCeil hc hx))).mpr
        (hall c (List.mem_append_right _ hc))

/-- **`producer`'s cases from the rules, extending the valuation**, on a trace `NR` keeps: the
earlier step that concluded the fact (`Sources.producerOn`) is one of a covering rule, and its
case holds (`producerCase_extends`), with the ordering of the step before the consuming one. -/
theorem producerBranches_extendsOn [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (htr : registry.DetailedTraces dt) (hn : NR dt)
    (hπ : Providers dt π) {F : GFactPattern Sig} {slot : TimeMetaId}
    (hfismem : Constraint.factInState F slot ∈ ctx.expand)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ producerBranches registry refs ctx F slot,
      CaseExtends registry dt π ctx tv iv ctx' := by
  obtain ⟨s, hsteps, hFmem⟩ := Ctx.expand_holds htr henv _ hfismem
  obtain ⟨j, hjlen, hji, hsource, hCj, hsidej, _, _, _⟩ :=
    (registry.resolveSources refs F).producerOn (registry.resolveSources_soundOn hrefs F) htr hn
      hsteps hFmem
  rw [GStep.mem_conclusion] at hCj
  obtain ⟨fp, hfpmem, hcev⟩ := hCj
  obtain ⟨hnoclash, u, hu, tv', iv', hivp, htv, hivold, hbody⟩ :=
    producerCase_extends htr hπ F henv hjlen hcev hsidej
  have hbranch : (Constraint.ltIdx ⟨ctxSlotCeil ctx⟩ slot ::
      withExploit registry
        (unifiedRuleBody (dt[j]'hjlen).lawfulRule u
          (max (metaCeil F.metas) (ctxTermCeil ctx)) ⟨ctxSlotCeil ctx⟩)
        (ctxSlotCeil ctx + 1) ++ ctx)
      ∈ producerBranches registry refs ctx F slot := by
    rw [producerBranches]
    simp only [List.mem_flatMap]
    refine ⟨_, hsource, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨fp, hfpmem, ?_⟩
    rw [hnoclash, hu]
    rfl
  refine ⟨_, hbranch, .of_subset (fun c hc => by simp [hc]) ⟨tv', iv', htv, hivold, ?_⟩⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    have hivslot : iv' slot = iv slot :=
      hivold slot (slot_lt_ctxSlotCeil_expand hfismem (by simp [Constraint.timeMetas]))
    rw [hivp, hivslot]
    exact hji
  · exact hbody c hc

/-- **`producer`'s cases, extending the valuation**, on a trace `NR` keeps: a refinement's cases
by its certificate in the extending form, read on the context's source view, which has the
context's constraints and slot ceiling; the rules' by `producerBranches_extendsOn`. -/
theorem producerCases_extendsOn [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hn : NR dt)
    (hπ : Providers dt π) {F : GFactPattern Sig} {slot : TimeMetaId}
    (hfismem : Constraint.factInState F slot ∈ ctx.expand)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ producerCases registry refs ctx F slot,
      CaseExtends registry dt π ctx tv iv ctx' := by
  unfold producerCases
  cases hrefined : (registry.resolveSources refs F).refined with
  | none => exact producerBranches_extendsOn refs hrefs htr hn hπ hfismem henv
  | some refined =>
      simp only
      cases halternatives : refined.alternatives ctx.sourceView with
      | none => exact producerBranches_extendsOn refs hrefs htr hn hπ hfismem henv
      | some cases =>
          obtain ⟨alternatives⟩ := refined
          have hcert : RefinedSources.ExtendsOn NR (⟨alternatives⟩ : RefinedSources registry F) :=
            registry.resolveSources_extendsOn hext F _ hrefined
          obtain ⟨sourceCase, hcase, tv', iv', htv, hiv, hholds⟩ :=
            hcert htr hfu hn halternatives (Ctx.mem_sourceView_of_mem_expand hfismem) hπ
              (Ctx.sourceView_holds htr henv)
          have hsub : ∀ c ∈ ctx, c ∈ ctx.sourceView := fun _ hc => Ctx.mem_sourceView_of_mem hc
          have hmat : ∀ c ∈ sourceCase.materialize slot ctx,
              c ∈ sourceCase.materialize slot ctx.sourceView := by
            intro c hc
            simp only [FactSourceCase.materialize, ctxSlotCeil_sourceView, List.mem_append]
              at hc ⊢
            rcases hc with hc | hc | hc
            · exact .inl hc
            · exact .inr (.inl hc)
            · exact .inr (.inr (hsub c hc))
          refine ⟨sourceCase.materialize slot ctx, List.mem_map.mpr ⟨sourceCase, hcase, rfl⟩,
            .of_subset (fun c hc => by simp [FactSourceCase.materialize, hc])
              ⟨tv', iv', fun m hm => htv m (Nat.lt_of_lt_of_le hm
                (ctxTermCeil_le_of_subset hsub)), fun x hx => hiv x (by
                  rw [ctxSlotCeil_sourceView]; exact hx), fun c hc => hholds c (hmat c hc)⟩⟩

/-- **`producer`, extending the valuation**, on a trace `NR` keeps: the first fact of the
context's expansion that is `F`. -/
theorem producer_extendsOn [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hn : NR dt)
    (hπ : Providers dt π) {F : GFactPattern Sig}
    (hred : checkProducerReduction registry refs ctx F = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkProducerReduction] at hred
  cases hslot : consumedSlot? F ctx.expand with
  | none => rw [hslot] at hred; simp at hred
  | some slot =>
    rw [hslot] at hred
    simp only [Option.some.injEq] at hred
    subst ctxs
    exact producerCases_extendsOn refs hrefs hext htr hfu hn hπ (consumedSlot?_mem hslot) henv

/-- **`producerAt`, extending the valuation**, on a trace `NR` keeps: the named fact of the
context's expansion. -/
theorem producerAt_extendsOn [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hn : NR dt)
    (hπ : Providers dt π) {F : GFactPattern Sig} {slot : TimeMetaId}
    (hred : checkProducerAtReduction registry refs ctx F slot = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkProducerAtReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst ctxs
  exact producerCases_extendsOn refs hrefs hext htr hfu hn hπ (List.contains_iff_mem.mp hmem) henv

/-- **`solvePremise`, extending the valuation**: the provider of the premise, which the trace's
provider assignment names, is a step of a rule of the registry; its case holds
(`producerCase_extends`) with the edge from its conclusion to the premise.  A `KD` premise, when
the registry's evidence records that only `irecv` and deconstruction rules conclude `KD`, has the
one case of a chain from a received output (`kdPremiseBranch_extends`), which keeps the
context. -/
theorem solvePremise_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) {t : TimeMetaId} {l : Nat}
    (hred : checkSolvePremiseReduction registry ctx t l = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkSolvePremiseReduction] at hred
  split at hred
  · rename_i n hn
    split at hred
    · rename_i P hP
      have hnmem : Constraint.node t n ∈ ctx := mem_nodesAt (List.mem_of_mem_head? hn)
      split at hred
      · -- a `KD` premise: the chain from a received output
        rename_i hkd
        simp only [Bool.and_eq_true] at hkd
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hkd.2
        rw [DeconstructionFirst.kdArg?_eq_some.mp hu] at hP
        simp only [Option.some.injEq] at hred
        subst hred
        exact ⟨_, List.mem_singleton_self _,
          .of_subset (fun c hc => by simp [kdPremiseBranch, hc])
            (kdPremiseBranch_extends registry (RegistryEvidence.kdFromOutputs_sound hkd.1) htr hπ
              henv hnmem hP)⟩
      simp only [Option.some.injEq] at hred
      subst hred
      have hnode := henv _ hnmem
      obtain ⟨ht, _, hprem⟩ := node_premise? hnode
      have htheory := registry.step_theory htr ht
      have hpl : dt.premise? (iv t) l = some (P.evalT registry.theory tv) := by
        refine GDetailedTrace.premise?_eq_some.mpr ⟨ht, ?_⟩
        have := hprem l
        rw [hP] at this
        simpa [GStep.premise?, htheory] using this
      obtain ⟨j, k, hπjk, hjt, hconc⟩ := hπ.supplies hpl
      obtain ⟨hjlen, hcj⟩ := GDetailedTrace.conclusion?_eq_some.mp hconc
      simp only [GStep.conclusion?, Option.map_eq_some_iff] at hcj
      obtain ⟨fp, hfpk, hcev⟩ := hcj
      obtain ⟨_, hsteps⟩ := htr
      obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hjlen
      obtain ⟨hnoclash, u, hu, tv', iv', hivp, htv, hivold, hbody⟩ :=
        producerCase_extends ⟨_, hsteps⟩ hπ P henv hjlen hcev htrans.side
      have hbranch : (Constraint.edge ⟨ctxSlotCeil ctx⟩ k t l ::
          withExploit registry
            (unifiedRuleBody (dt[j]'hjlen).lawfulRule u
              (max (metaCeil P.metas) (ctxTermCeil ctx)) ⟨ctxSlotCeil ctx⟩)
            (ctxSlotCeil ctx + 1) ++ ctx)
          ∈ solvePremiseBranches registry ctx P t l := by
        rw [solvePremiseBranches]
        simp only [List.mem_flatMap]
        refine ⟨_, htrans.rule_mem, ?_⟩
        rw [List.mem_filterMap]
        refine ⟨(fp, k), List.mk_mem_zipIdx_iff_getElem?.mpr hfpk, ?_⟩
        simp only [hnoclash, hu]
        rfl
      refine ⟨_, hbranch, .of_subset (fun c hc => by simp [hc]) ⟨tv', iv', htv, hivold, ?_⟩⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · have hivt : iv' t = iv t :=
          hivold t (slot_lt_ctxSlotCeil hnmem (by simp [Constraint.timeMetas]))
        refine ⟨P.evalT registry.theory tv, ?_, ?_, ?_, ?_⟩
        · rw [hivp, hivt]; exact hjt
        · rw [hivp]; exact hconc
        · rw [hivt]; exact hpl
        · rw [hivp, hivt]; exact hπjk
      · exact hbody c hc
    · simp at hred
  · simp at hred

/-! ## Chains -/

/-- **`kdSource`, extending the valuation, with its ceilings** (`kdSource_extends`). -/
theorem kdSource_caseExtends [E : RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    {u : Sig.GTermPattern} {s : TimeMetaId}
    (hred : checkKdSourceReduction registry ctx u s = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkKdSourceReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  simp only [Option.some.injEq] at hred
  subst hred
  exact ⟨_, List.mem_singleton_self _, .of_subset (fun c hc => by simp [kdSourceBranch, hc])
    (kdSource_extends registry (E.kdFromOutputs_sound hg.1) htr henv hg.2)⟩

/-- Every case of a chain's step keeps the context. -/
theorem chainStepBranches_subset [RegistryEvidence registry] {t u : Sig.GTermPattern}
    {c s : TimeMetaId} {ctx' : Ctx Sig} (h : ctx' ∈ chainStepBranches registry ctx t c u s) :
    ∀ x ∈ ctx, x ∈ ctx' := by
  intro x hx
  simp only [chainStepBranches, List.mem_append, List.mem_filterMap] at h
  rcases h with h | ⟨lr, -, h⟩
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact List.mem_append_right _ hx
    · simp at h
  · split at h
    · split at h
      · simp at h
      · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp h
        exact List.mem_append_right _ hx
    · simp at h

/-- **`kdChainStep`, extending the valuation, with its ceilings**
(`chainStepBranches_extends`). -/
theorem kdChainStep_caseExtends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) {t u : Sig.GTermPattern} {c s : TimeMetaId}
    (hred : checkChainStepReduction registry ctx t c u s = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkChainStepReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [List.contains_iff_mem] at hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨ctx', hctx', h⟩ := chainStepBranches_extends registry htr hπ henv hg
  exact ⟨ctx', hctx', .of_subset (chainStepBranches_subset hctx') h⟩

/-- Every case of a link of a chain between two positions keeps the context. -/
theorem chainStepAtBranches_subset [RegistryEvidence registry] {s t : TimeMetaId} {k l : Nat}
    {a u : Sig.GTermPattern} {ctx' : Ctx Sig}
    (h : ctx' ∈ chainStepAtBranches registry ctx s k t l a u) : ∀ x ∈ ctx, x ∈ ctx' := by
  intro x hx
  simp only [chainStepAtBranches, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨lr, -, h⟩
  · split at h
    · rw [List.mem_singleton] at h
      subst h
      exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    · simp at h
  · split at h
    · obtain ⟨⟨P, kd⟩, -, h⟩ := List.mem_filterMap.mp h
      split at h
      · split at h
        · simp at h
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp h
          exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
      · simp at h
    · simp at h

/-- **`chainStep`, extending the valuation, with its ceilings**
(`chainStepAtBranches_extends`). -/
theorem chainStep_caseExtends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hπ : Providers dt π) {s t : TimeMetaId} {k l : Nat}
    (hred : checkChainStepAtReduction registry ctx s k t l = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkChainStepAtReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [List.contains_iff_mem] at hg
  split at hred
  · rename_i a u ha hu
    simp only [Option.some.injEq] at hred
    subst hred
    obtain ⟨ns, hns, ha'⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨nt, hnt, hu'⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨ctx', hctx', h⟩ := chainStepAtBranches_extends registry htr hπ henv hg
      (mem_nodesAt (List.mem_of_mem_head? hns)) ha' (mem_nodesAt (List.mem_of_mem_head? hnt)) hu'
    exact ⟨ctx', hctx', .of_subset (chainStepAtBranches_subset hctx') h⟩
  · simp at hred

/-! ## An equation solved for a metavariable -/

/-- **`solveFor`, extending the valuation**: its one case holds under the context's valuations
(`checkSolveForReduction_iff`), and has the context's slots: the constraints it drops are
equations.  It drops the equation it solves, and with it a metavariable that occurs in no other
constraint and not in the definition: the case is in the extending form when it has the
context's term ceiling at least. -/
theorem solveFor_extends {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hred : checkSolveForReduction registry ctx l r x t = some ctxs)
    (hceil : ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx')
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  obtain ⟨ctx', hctxs, hiff⟩ := checkSolveForReduction_iff (π := π) (dt := dt) registry hred tv iv
  have hctx' := (checkSolveForReduction_cases hred).1.symm.trans hctxs
  rw [List.cons.injEq] at hctx'
  subst hctxs
  refine ⟨ctx', List.mem_singleton_self _, hceil _ (List.mem_singleton_self _),
    ctxSlotCeil_le_of fun c hc y hy => ?_, extends_of_holds (hiff.mpr henv)⟩
  rw [← hctx'.1]
  by_cases he : isEquationOf l r c = true
  · simp only [isEquationOf, Bool.or_eq_true, beq_iff_eq] at he
    rcases he with rfl | rfl <;>
      simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
  · exact slot_lt_ctxSlotCeil
      (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc, by simpa using he⟩)) hy

/-! ## The ceilings of `substitute`'s case -/

/-- A metavariable of a pattern that the substitution keeps is one of the substituted pattern. -/
theorem mem_metas_subst_self {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (hσ : m ∈ (σ m).metas) : ∀ p : Sig.GTermPattern, m ∈ p.metas → m ∈ (p.subst σ).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro h
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h
      subst h
      simpa using hσ
  | concrete t => intro h; simp at h
  | func f args ih =>
      intro h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at h
      obtain ⟨a, ha, hm⟩ := h
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hm⟩

theorem fact_mem_metas_subst_self {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (hσ : m ∈ (σ m).metas) (F : GFactPattern Sig) (h : m ∈ F.metas) :
    m ∈ (F.subst σ).metas := by
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.subst, GFactPattern.metas_In, GFactPattern.metas_Out,
        GFactPattern.metas_Fr, GFactPattern.metas_KD, GFactPattern.metas_KU] at h ⊢
      exact mem_metas_subst_self hσ p h
  | ProtoFact s args =>
      simp only [GFactPattern.subst, GFactPattern.metas_ProtoFact, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨a, ha, hm⟩ := h
      exact ⟨_, ⟨a, ha, rfl⟩, mem_metas_subst_self hσ a hm⟩

theorem action_mem_metas_subst_self {σ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (hσ : m ∈ (σ m).metas) (A : GActionPattern Sig) (h : m ∈ A.metas) :
    m ∈ (A.subst σ).metas := by
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.subst, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at h ⊢
      exact mem_metas_subst_self hσ p h
  | ProtoAction s args =>
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨a, ha, hm⟩ := h
      exact ⟨_, ⟨a, ha, rfl⟩, mem_metas_subst_self hσ a hm⟩

/-- A metavariable of a formula that the substitution keeps, and every binder's shadowing of it
keeps, is one of the substituted formula. -/
theorem formula_mem_termMetas_subst_self {m : TermMetaId} :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      m ∈ (σ m).metas → m ∈ φ.termMetas → m ∈ (φ.subst σ ρ).termMetas
  | .tt, _, _, _, h | .ff, _, _, _, h => by
      simp [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] at h
  | .atom b a, σ, ρ, hσ, h => by
      have hatom : m ∈ a.toTrace.termMetas → m ∈ (a.subst σ ρ).toTrace.termMetas := by
        intro h
        cases a with
        | action A i =>
            simp only [FormulaAtom.toTrace, TraceFormula.termMetas, FormulaAtom.subst] at h ⊢
            exact action_mem_metas_subst_self hσ A h
        | tLt i j | tEq i j =>
            simp [FormulaAtom.toTrace, TraceFormula.termMetas] at h
        | mEq p q =>
            simp only [FormulaAtom.toTrace, TraceFormula.termMetas, FormulaAtom.subst,
              List.mem_append] at h ⊢
            exact h.imp (mem_metas_subst_self hσ p) (mem_metas_subst_self hσ q)
      cases b <;>
        simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
          NNFFormula.subst] using hatom (by
            simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using h)
  | .and l r, σ, ρ, hσ, h | .or l r, σ, ρ, hσ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append, NNFFormula.subst] at h ⊢
      exact h.imp (formula_mem_termMetas_subst_self l σ ρ hσ)
        (formula_mem_termMetas_subst_self r σ ρ hσ)
  | .allM s x b, σ, ρ, hσ, h | .exM s x b, σ, ρ, hσ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.subst] at h ⊢
      refine formula_mem_termMetas_subst_self b (shadowT σ x) ρ ?_ h
      unfold shadowT
      split
      · rename_i hmx
        subst hmx
        simp
      · exact hσ
  | .allT i b, σ, ρ, hσ, h | .exT i b, σ, ρ, hσ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.subst] at h ⊢
      exact formula_mem_termMetas_subst_self b σ (shadowI ρ i) hσ h

/-- A slot of a formula that the renaming keeps, and every binder's shadowing of it keeps, is one
of the substituted formula. -/
theorem formula_mem_timeMetas_subst_self {y : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      ρ y = y → y ∈ φ.timeMetas → y ∈ (φ.subst σ ρ).timeMetas
  | .tt, _, _, _, h | .ff, _, _, _, h => by
      simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] at h
  | .atom b a, σ, ρ, hρ, h => by
      have hatom : y ∈ a.toTrace.timeMetas → y ∈ (a.subst σ ρ).toTrace.timeMetas := by
        intro h
        cases a with
        | action A i =>
            simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, FormulaAtom.subst,
              List.mem_singleton] at h ⊢
            subst h
            exact hρ.symm
        | tLt i j | tEq i j =>
            simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, FormulaAtom.subst,
              List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with rfl | rfl
            · exact .inl hρ.symm
            · exact .inr hρ.symm
        | mEq p q => simp [FormulaAtom.toTrace, TraceFormula.timeMetas] at h
      cases b <;>
        simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
          NNFFormula.subst] using hatom (by
            simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using h)
  | .and l r, σ, ρ, hρ, h | .or l r, σ, ρ, hρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        List.mem_append, NNFFormula.subst] at h ⊢
      exact h.imp (formula_mem_timeMetas_subst_self l σ ρ hρ)
        (formula_mem_timeMetas_subst_self r σ ρ hρ)
  | .allM s x b, σ, ρ, hρ, h | .exM s x b, σ, ρ, hρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.subst] at h ⊢
      exact formula_mem_timeMetas_subst_self b (shadowT σ x) ρ hρ h
  | .allT i b, σ, ρ, hρ, h | .exT i b, σ, ρ, hρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.subst] at h ⊢
      refine formula_mem_timeMetas_subst_self b σ (shadowI ρ i) ?_ h
      unfold shadowI
      split
      · rename_i hyi
        exact hyi.symm
      · exact hρ

/-- `substAt x t` keeps every metavariable but `?x`. -/
theorem mem_metas_substAt {x m : TermMetaId} {t : Sig.GTermPattern} (hmx : m ≠ x) :
    m ∈ (substAt x t m).metas := by
  simp [substAt, hmx]

/-- **A metavariable of a constraint other than `?x` is one of the constraint with `?x`
replaced.** -/
theorem Constraint.mem_termMetas_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {m : TermMetaId} (hm : m ∈ c.termMetas)
    (hmx : m ≠ x) : m ∈ (c.substitute T x t).termMetas := by
  have hσ := mem_metas_substAt (t := t) hmx
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.termMetas, substFormula] at hm ⊢
      split_ifs
      · exact hm
      · exact formula_mem_termMetas_subst_self φ _ id hσ hm
      · exact hm
  | frPremise n s =>
      simp only [Constraint.substitute, Constraint.termMetas] at hm ⊢
      exact mem_metas_subst_self hσ n hm
  | factInState F s | premiseAt F s | conclusionAt F s =>
      simp only [Constraint.substitute, Constraint.termMetas] at hm ⊢
      exact fact_mem_metas_subst_self hσ F hm
  | termCondition cond =>
      cases cond <;>
        simp only [Constraint.substitute, Constraint.termMetas, GTermCondition.subst,
          GTermCondition.metas] at hm ⊢ <;>
        exact mem_metas_subst_self hσ _ hm
  | ruleAt r s => simp [Constraint.termMetas] at hm
  | kdChain a c b s =>
      simp only [Constraint.substitute, Constraint.termMetas, List.mem_append] at hm ⊢
      exact hm.imp (mem_metas_subst_self hσ a) (mem_metas_subst_self hσ b)
  | node s n =>
      simp only [Constraint.substitute, Constraint.termMetas, Node.metas, List.mem_flatMap]
        at hm ⊢
      obtain ⟨p, hp, hmp⟩ := hm
      refine ⟨p, hp, ?_⟩
      simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map] at hmp ⊢
      cases h : n.inst[p.val]? with
      | none => rw [h] at hmp; simpa using hmp
      | some q => rw [h] at hmp; simpa using mem_metas_subst_self hσ q hmp
  | edge s k u l | chain s k u l => simp [Constraint.termMetas] at hm
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · simp only [Constraint.termMetas] at hm ⊢
        exact mem_metas_subst_self hσ p hm
      · exact hm

/-- **A slot of a constraint is one of the constraint with `?x` replaced.** -/
theorem Constraint.mem_timeMetas_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {y : TimeMetaId} (hy : y ∈ c.timeMetas) :
    y ∈ (c.substitute T x t).timeMetas := by
  cases c with
  | formula φ =>
      simp only [Constraint.substitute, Constraint.timeMetas, substFormula] at hy ⊢
      split_ifs
      · exact hy
      · exact formula_mem_timeMetas_subst_self φ _ id rfl hy
      · exact hy
  | irreducible p =>
      simp only [Constraint.substitute]
      split <;> exact hy
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ => exact hy

/-- **The case of `substitute` has the context's ceilings at least**: every constraint of the
context is in it with `?x` replaced, which keeps its slots and its metavariables but `?x`, and
`?x` stays in the defining equation. -/
theorem substitute_ceil {x : TermMetaId} {t : Sig.GTermPattern}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs) :
    ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx' ∧ ctxSlotCeil ctx ≤ ctxSlotCeil ctx' := by
  have key : ∀ ctx' : Ctx Sig, (∀ c ∈ ctx, c.substitute registry.theory x t ∈ ctx') →
      (Constraint.eqTerm (.metaVar x) t ∈ ctx' ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx') →
      ctxTermCeil ctx ≤ ctxTermCeil ctx' ∧ ctxSlotCeil ctx ≤ ctxSlotCeil ctx' := by
    intro ctx' hmap hdef
    refine ⟨ctxTermCeil_le_of fun c hc m hm => ?_, ctxSlotCeil_le_of fun c hc y hy =>
      slot_lt_ctxSlotCeil (hmap c hc) (Constraint.mem_timeMetas_substitute _ hy)⟩
    by_cases hmx : m = x
    · subst hmx
      rcases hdef with h | h
      · exact le_ctxTermCeil_of_mem h (by
          simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.termMetas])
      · exact le_ctxTermCeil_of_mem h (by
          simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
            FormulaAtom.toTrace, TraceFormula.termMetas])
    · exact le_ctxTermCeil_of_mem (hmap c hc) (Constraint.mem_termMetas_substitute _ hm hmx)
  have hself := Constraint.substitute_definition registry.theory x t
  intro ctx' hctx'
  rcases checkSubstituteReduction_cases hred with ⟨rfl, hm⟩ | ⟨rfl, _⟩
  · rw [List.mem_singleton] at hctx'
    subst hctx'
    refine key _ (fun c hc => List.mem_map_of_mem hc) ?_
    rcases hm with hm | hm
    · have := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
      rw [hself.1] at this
      exact .inl this
    · have := List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hm
      rw [hself.2] at this
      exact .inr this
  · rw [List.mem_singleton] at hctx'
    subst hctx'
    exact key _ (fun c hc => List.mem_cons_of_mem _ (List.mem_map_of_mem hc))
      (.inl List.mem_cons_self)

/-- **`substitute`, extending the valuation**: its one case holds under the context's valuations
(`substitute_holds`), and has the context's ceilings at least (`substitute_ceil`). -/
theorem substitute_extends {x : TermMetaId} {t : Sig.GTermPattern}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  obtain ⟨ctx', hctx', h⟩ := substitute_holds hred henv
  obtain ⟨hT, hS⟩ := substitute_ceil hred ctx' hctx'
  exact ⟨ctx', hctx', hT, hS, extends_of_holds h⟩

end New

/-! ## Every reduction -/

/-- **Reduction soundness in the extending form**, on a valid trace `NR` keeps, for sources
certified over the traces `NR` keeps, in the extending form too: if `checkReduction` accepts a
reduction in a context that holds under `tv`, `iv` with a provider assignment of the trace, one of
its cases has the context's ceilings at least, and holds under valuations that agree with `tv`,
`iv` below the context's ceilings (`CaseExtends`).  Only `producer` and `producerAt` read the
sources' certificates and `hn`.  A `solveFor` is asked to keep the term ceiling (`hceil`): its
case drops the equation it solves, and with it a metavariable that occurs nowhere else
(`solveFor_extends`). -/
theorem checkReduction_caseExtendsOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) {NR : GDetailedTrace Sig → Prop}
    (hrefs : ∀ r ∈ refs, r.SoundOn NR) (hext : ∀ r ∈ refs, r.ExtendsOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (hn : NR dt) (hπ : Providers dt π) {ctx : Ctx Sig} {r : Reduction Sig}
    {ctxs : List (Ctx Sig)} (hred : checkReduction registry refs ctx r = some ctxs)
    (hceil : ∀ l r' x t, r = .solveFor l r' x t →
      ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx')
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  cases r with
  | producer F => exact producer_extendsOn refs hrefs hext htr hfu hn hπ hred henv
  | consumes A L off => exact consumes_extends htr hred henv
  | actionOrigin A => exact actionOrigin_extends htr hπ hred henv
  | freshUnique nPat => exact freshUnique_extends htr hfu hred henv
  | openExistsAction phi => exact openExistsAction_extends hred henv
  | decomposeFormula phi => exact decomposeFormula_extends hred henv
  | stepActionEq A₁ A₂ => exact stepActionEq_extends htr hred henv
  | rewriteObserved A src dst => exact rewriteObserved_extends htr hred henv
  | rewriteFact F src dst => exact rewriteFact_extends htr hred henv
  | decomposeTermEq lhs rhs => exact decomposeTermEq_extends hred henv
  | openExistsFormula phi => exact openExistsFormula_extends hred henv
  | chainUnique A nPat chain off => exact chainUnique_extends htr hfu hred henv
  | actionOriginAt A slot => exact actionOriginAt_extends htr hπ hred henv
  | splitEq a b => exact splitEq_extends htr hred henv
  | consumerCollide nPat chain off => exact consumerCollide_extends htr hfu hred henv
  | splitAtoms l r => exact splitAtoms_extends htr hred henv
  | conclusionEq F G s t => exact conclusionEq_extends htr hred henv
  | instantiate φ σ ρ => exact instantiate_extends htr hπ hred henv
  | openExistsMsg φ => exact openExistsMsg_extends hred henv
  | kuLog t s => exact kuLog_extends htr hred henv
  | kuFact t j => exact kuFact_extends htr hred henv
  | inLog t s => exact inLog_extends htr hred henv
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ =>
      simp [checkReduction] at hred
  | producerAt F slot => exact producerAt_extendsOn refs hrefs hext htr hfu hn hπ hred henv
  | instanceEq s t => exact instanceEq_extends htr hred henv
  | splitNotBefore i j => exact splitNotBefore_extends hred henv
  | kdSource u s => exact kdSource_caseExtends htr hred henv
  | kdChainStep t c u s => exact kdChainStep_caseExtends htr hπ hred henv
  | chainStep s k t l => exact chainStep_caseExtends htr hπ hred henv
  | nodeEq s t => exact nodeEq_extends registry hred henv
  | solvePremise t l => exact solvePremise_extends htr hπ hred henv
  | edgeUnique e₁ e₂ => exact edgeUnique_extends registry hred hπ henv
  | solveAction s A => exact solveAction_extends htr hπ hred henv
  | variants l r => exact variants_extends hred henv
  | irreducibleEq l r p q => exact irreducibleEq_extends hred henv
  | substitute x t => exact substitute_extends hred henv
  | solveFor l r x t => exact solveFor_extends hred (hceil l r x t rfl) henv

end Tamalean.Core.Refutation.Checker
