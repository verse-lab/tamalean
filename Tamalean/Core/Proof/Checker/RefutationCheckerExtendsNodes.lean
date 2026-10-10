import Tamalean.Core.Proof.Checker.RefutationCheckerExtends
import Tamalean.Core.Proof.Checker.KdChainsSound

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

/-! ## A node -/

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
  | producer F => exact producer_extendsOn registry refs hrefs hext htr hfu hn hπ hred henv
  | consumes A L off => exact consumes_extends registry htr hred henv (Ctx.expand_holds htr henv)
  | actionOrigin A =>
      exact actionOrigin_extends registry htr hπ hred henv (Ctx.expand_holds htr henv)
  | freshUnique nPat => exact freshUnique_extends htr hfu hred henv
  | openExistsAction phi => exact openExistsAction_extends hred henv
  | decomposeFormula phi => exact decomposeFormula_extends hred henv
  | stepActionEq A₁ A₂ => exact stepActionEq_extends htr hred henv
  | rewriteObserved A src dst => exact rewriteObserved_extends htr hred henv
  | rewriteFact F src dst => exact rewriteFact_extends htr hred henv
  | decomposeTermEq lhs rhs => exact decomposeTermEq_extends registry hred henv
  | openExistsFormula phi => exact openExistsFormula_extends hred henv
  | chainUnique A nPat chain off => exact chainUnique_extends htr hfu hred henv
  | actionOriginAt A slot =>
      exact actionOriginAt_extends registry htr hπ hred henv (Ctx.expand_holds htr henv)
  | splitEq a b => exact splitEq_extends registry hred henv (Ctx.expand_holds htr henv)
  | consumerCollide nPat chain off =>
      exact consumerCollide_extends registry htr hfu hred henv (Ctx.expand_holds htr henv)
  | splitAtoms l r => exact splitAtoms_extends registry hred henv (Ctx.expand_holds htr henv)
  | conclusionEq F G s t =>
      exact conclusionEq_extends registry htr hred henv (Ctx.expand_holds htr henv)
  | instantiate φ σ ρ => exact instantiate_extends registry htr hπ hred henv
  | openExistsMsg φ => exact openExistsMsg_extends hred henv
  | kuLog t s => exact kuLog_extends registry htr hred henv
  | kuFact t j => exact kuFact_extends registry htr hred henv
  | inLog t s => exact inLog_extends registry htr hred henv
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _ =>
      simp [checkReduction] at hred
  | producerAt F slot =>
      exact producerAt_extendsOn registry refs hrefs hext htr hfu hn hπ hred henv
  | instanceEq s t => exact instanceEq_extends registry htr hred henv (Ctx.expand_holds htr henv)
  | splitNotBefore i j => exact splitNotBefore_extends registry hred henv
  | kdSource u s => exact kdSource_caseExtends registry htr hred henv
  | kdChainStep t c u s => exact kdChainStep_caseExtends registry htr hπ hred henv
  | chainStep s k t l => exact chainStep_caseExtends registry htr hπ hred henv
  | nodeEq s t => exact nodeEq_extends registry hred henv
  | solvePremise t l => exact solvePremise_extends registry htr hπ hred henv
  | edgeUnique e₁ e₂ => exact edgeUnique_extends registry hred hπ henv
  | solveAction s A =>
      exact solveAction_extends registry htr hπ hred henv (Ctx.expand_holds htr henv)
  | variants l r => exact variants_extends registry hred henv
  | irreducibleEq l r p q => exact irreducibleEq_extends registry hred henv
  | substitute x t => exact substitute_extends registry hred henv
  | solveFor l r x t => exact solveFor_extends registry hred (hceil l r x t rfl) henv

end Tamalean.Core.Refutation.Checker
