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
      exact openExistsGeneral_extends registry hm' hred' henv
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
  | kuLog t s => exact kuLog_extends registry htr hred henv
  | kuFact t j => exact kuFact_extends registry htr hred henv
  | inLog t s => exact inLog_extends registry htr hred henv
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ =>
      simp [checkReduction] at hred
  | producerAt F slot => exact producerAt_extendsOn refs hrefs hext htr hfu hn hπ hred henv
  | instanceEq s t => exact instanceEq_extends htr hred henv
  | splitNotBefore i j => exact splitNotBefore_extends hred henv
  | kdSource u s => exact kdSource_caseExtends registry htr hred henv
  | kdChainStep t c u s => exact kdChainStep_caseExtends registry htr hπ hred henv
  | chainStep s k t l => exact chainStep_caseExtends registry htr hπ hred henv
  | nodeEq s t => exact nodeEq_extends registry hred henv
  | solvePremise t l => exact solvePremise_extends htr hπ hred henv
  | edgeUnique e₁ e₂ => exact edgeUnique_extends registry hred hπ henv
  | solveAction s A => exact solveAction_extends htr hπ hred henv
  | variants l r => exact variants_extends registry hred henv
  | irreducibleEq l r p q => exact irreducibleEq_extends registry hred henv
  | substitute x t => exact substitute_extends registry hred henv
  | solveFor l r x t => exact solveFor_extends registry hred (hceil l r x t rfl) henv

end Tamalean.Core.Refutation.Checker
