import Tamalean.Core.Proof.Checker.RefutationCheckerExtendsNodes

/-!
# The checker over non-redundant traces, in the extending form

The reductions that need non-redundant traces in the form that **extends the valuation**: eager
splitting (`kuImplicit`, of a transparent application or of a union) logs the arguments' `KU` at
new slots from the context's ceiling; the merges (`kuUnique`, `kdUnique`) and the ordering
(`kdBeforeKu`) add what holds under the context's valuations.  With every other reduction
(`checkReduction_caseExtendsOn`), one reduction over non-redundant traces has a case in the
extending form (`checkReductionR_caseExtends`); `checkReductionR_extends` is its statement as the
chain arms have it (`chainStepBranches_extends`), and `checkReductionR_extends_all` the one over
every trace.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

section Arms

variable {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
  {ctxs : List (Ctx Sig)} {tv : Sig.TermValuation} {iv : TimeValuation}

/-- **The logged `KU` of `as` at new slots before `#j`, extending the valuation**, when each was
logged before the step of `#j`: the new slots take the positions of those steps. -/
theorem kuImplicitAdded_extends (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {j : TimeMetaId} {x : Constraint Sig} (hx : x ∈ ctx) (hjx : j ∈ x.timeMetas)
    (as : List Sig.GTermPattern)
    (hw : ∀ m (hm : m < as.length), ∃ k, ∃ hk : k < dt.length, k < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[k]'hk).label) :
    CaseExtends registry dt π ctx tv iv (kuImplicitAdded (ctxSlotCeil ctx) j 0 as ++ ctx) := by
  let w : Nat → Nat := fun m => if h : m < as.length then Classical.choose (hw m h) else 0
  have hwspec : ∀ m (hm : m < as.length), ∃ hk : w m < dt.length, w m < iv j ∧
      GAction.KU (registry.theory.normTerm ((as[m]).eval tv)) ∈ (dt[w m]'hk).label := by
    intro m hm
    simp only [w, hm, ↓reduceDIte]
    exact Classical.choose_spec (hw m hm)
  let c := ctxSlotCeil ctx
  let iv' : TimeValuation := fun s => if c ≤ s.val then w (s.val - c) else iv s
  have hagree : ∀ s : TimeMetaId, s.val < ctxSlotCeil ctx → iv' s = iv s := by
    intro s hs
    simp only [iv', c]
    rw [ite_eq_right (by omega)]
  have hjv : iv' j = iv j := hagree j (slot_lt_ctxSlotCeil hx hjx)
  refine .append_agree henv (fun _ _ => rfl) hagree fun x hx => ?_
  obtain ⟨m, hm, hx⟩ := mem_kuImplicitAdded hx
  have hiv' : iv' ⟨c + 0 + m⟩ = w m := by
    simp only [iv']
    rw [ite_eq_left (by simp)]
    congr 1
    omega
  obtain ⟨hk, hlt, hl⟩ := hwspec m hm
  rcases hx with rfl | rfl
  · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      evalT_actKU]
    rw [hiv']
    exact ⟨hk, hl⟩
  · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    rw [hiv', hjv]
    exact hlt

/-- **Eager splitting, extending the valuation**, on the traces the evidence covers
(`TransparentSplit`): the arguments' `KU` were logged before, at the new slots. -/
theorem kuImplicit_extends (transparent : List (Sig.FunSym × Nat))
    {NR : GDetailedTrace Sig → Prop} (hev : ∀ p ∈ transparent, TransparentSplit registry NR p.1 p.2)
    (hv : registry.ValidTrace dt) (hn : NR dt) {t : Sig.GTermPattern} {j : TimeMetaId}
    (hred : checkKuImplicitReduction registry transparent ctx t j = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  cases t with
  | metaVar _ => simp [checkKuImplicitReduction] at hred
  | concrete _ => simp [checkKuImplicitReduction] at hred
  | func f as =>
    simp only [checkKuImplicitReduction] at hred
    split at hred
    case isFalse => simp at hred
    case isTrue hg =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hg
    obtain ⟨⟨⟨p, hp, hpf, hpn⟩, harg⟩, hobs⟩ := hg
    simp only [Option.some.injEq] at hred
    subst hred
    have hex := Ctx.expand_holds hv.1 henv
    have hobs' : ∃ hj : iv j < dt.length,
        GAction.KU (registry.theory.normTerm ((GTermPattern.func f as).eval tv)) ∈
          (dt[iv j]'hj).label := by
      rcases hobs with hobs | hobs
      · have ho := hex _ hobs
        simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          evalT_actKU] at ho
        exact ho
      · exact logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hobs
    have hslot : ∃ x ∈ ctx, j ∈ x.timeMetas := by
      rcases hobs with hobs | hobs
      · exact Ctx.slot_of_mem_expand hobs (by
          simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas,
            NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      · obtain ⟨x, hx, hjx⟩ := logsKUAfter_slot hobs
        exact Ctx.slot_of_mem_expand hx hjx
    obtain ⟨hj, hlab⟩ := hobs'
    have hnorm : registry.theory.normTerm ((GTermPattern.func f as).eval tv) =
        .func f (as.map fun a => registry.theory.normTerm (a.eval tv)) := by
      rw [GTermPattern.eval_func, registry.theory.argwise_sound f harg, List.map_map]
      rfl
    rw [hnorm] at hlab
    rw [← hpf] at hlab
    have hsplit := hev p hp dt hv hn (iv j) hj _ (by simp [hpn]) hlab
    obtain ⟨x, hx, hjx⟩ := hslot
    exact ⟨_, List.mem_singleton_self _, kuImplicitAdded_extends henv hx hjx as fun m hm =>
      hsplit _ (List.mem_map.mpr ⟨as[m], List.getElem_mem hm, rfl⟩)⟩

/-- **Eager splitting of a union, extending the valuation**, on the traces the evidence covers
(`UnionSplit`): the `KU` of the parts that denote elements were logged before, at the new
slots. -/
theorem kuUnion_extends (unions : List Sig.FunSym) {NR : GDetailedTrace Sig → Prop}
    (hev : ∀ u ∈ unions, UnionSplit registry NR u)
    (hv : registry.ValidTrace dt) (hn : NR dt) {t : Sig.GTermPattern} {j : TimeMetaId}
    (hred : checkKuUnionReduction registry unions ctx t j = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  unfold checkKuUnionReduction at hred
  split at hred
  case h_2 => simp at hred
  case h_1 u a b =>
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hu, hobs⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨hcar, hsplit⟩ := hev u hu
  have hex := Ctx.expand_holds hv.1 henv
  have hobs' : ∃ hj : iv j < dt.length,
      GAction.KU (registry.theory.normTerm ((GTermPattern.func u [a, b]).eval tv)) ∈
        (dt[iv j]'hj).label := by
    rcases hobs with hobs | hobs
    · have ho := hex _ hobs
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU] at ho
      exact ho
    · exact logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hobs
  have hslot : ∃ x ∈ ctx, j ∈ x.timeMetas := by
    rcases hobs with hobs | hobs
    · exact Ctx.slot_of_mem_expand hobs (mem_timeMetas_observed _ j)
    · obtain ⟨x, hx, hjx⟩ := logsKUAfter_slot hobs
      exact Ctx.slot_of_mem_expand hx hjx
  obtain ⟨hj, hlab⟩ := hobs'
  have happ : Spine.IsApp u (registry.theory.normTerm ((GTermPattern.func u [a, b]).eval tv)) := by
    rw [GTermPattern.eval_func]
    exact hcar.isApp _ _
  have hfirst := hsplit dt hv hn (iv j) hj _ hlab
  rw [unionElements_of_isApp happ] at hfirst
  obtain ⟨x, hx, hjx⟩ := hslot
  refine ⟨_, List.mem_singleton_self _, kuImplicitAdded_extends henv hx hjx _ fun m hm =>
    hfirst _ ?_⟩
  obtain ⟨hpart, hel⟩ := List.mem_filter.mp (List.getElem_mem hm)
  refine mem_bag_of_unionPatternParts hcar tv _ _ hpart _ ?_
  rw [AC.bag_of_not_app u (not_isApp_of_elementPattern hel hex)]
  exact List.mem_singleton_self _

/-- **The merge of two logged `KU`, extending the valuation**, on the traces the evidence covers
(`KUUnique`): the two slots are one time point. -/
theorem kuUnique_extends {enabled : Bool} {NR : GDetailedTrace Sig → Prop}
    (hev : enabled = true → KUUnique registry NR) (hv : registry.ValidTrace dt) (hn : NR dt)
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (hred : checkKuUniqueReduction registry enabled ctx t i j = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkKuUniqueReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  obtain ⟨⟨hen, -⟩, hlog⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  have hex := Ctx.expand_holds hv.1 henv
  have hboth : (∃ hi : iv i < dt.length,
        GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).label) ∧
      ∃ hj : iv j < dt.length,
        GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).label := by
    rcases hlog with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hoi := hex _ hi
      have hoj := hex _ hj
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        evalT_actKU] at hoi hoj
      exact ⟨hoi, hoj⟩
    · exact ⟨logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hi,
        logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hj⟩
  obtain ⟨⟨hi', hli⟩, hj', hlj⟩ := hboth
  exact ⟨_, List.mem_singleton_self _,
    .cons henv (Constraint.eqIdx_holds (hev hen dt hv hn _ _ hi' hj' _ hli hlj))⟩

/-- **The merge of two conclusions `KD`, extending the valuation**, on the traces the evidence
covers (`KDUnique`): the two steps are one. -/
theorem kdUnique_extends {enabled : Bool} {NR : GDetailedTrace Sig → Prop}
    (hev : enabled = true → KDUnique registry NR) (hv : registry.ValidTrace dt) (hn : NR dt)
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (hred : checkKdUniqueReduction registry enabled ctx t i j = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkKdUniqueReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hg
  obtain ⟨⟨hen, -⟩, hrec⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  have hex := Ctx.expand_holds hv.1 henv
  have hboth : (∃ hi : iv i < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv i]'hi).conclusion) ∧
      ∃ hj : iv j < dt.length,
        GFact.KD (registry.theory.normTerm (t.eval tv)) ∈ (dt[iv j]'hj).conclusion := by
    rcases hrec with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have hci := hex _ hi
      have hcj := hex _ hj
      simp only [Constraint.holds, evalT_KD] at hci hcj
      exact ⟨hci, hcj⟩
    · exact ⟨concludesKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hi,
        concludesKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hj⟩
  obtain ⟨⟨hi', hki⟩, hj', hkj⟩ := hboth
  exact ⟨_, List.mem_singleton_self _,
    .cons henv (Constraint.eqIdx_holds (hev hen dt hv hn _ _ hi' hj' _ hki hkj))⟩

/-- **The ordering of a deconstruction before a construction, extending the valuation**, on the
traces the evidence covers (`KDBeforeKU`): its case holds under the context's valuations
(`kdBeforeKu_concluded`, `kdBeforeKu_inState`). -/
theorem kdBeforeKu_extends {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {NR : GDetailedTrace Sig → Prop} (hev : enabled = true → KDBeforeKU registry NR heads)
    (hv : registry.ValidTrace dt) (hn : NR dt) {t : Sig.GTermPattern} {i j : TimeMetaId}
    (hred : checkKdBeforeKuReduction registry enabled heads ctx t i j = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkKdBeforeKuReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hen =>
  have hord := hev hen
  have hex := Ctx.expand_holds hv.1 henv
  have hcase : ∀ new : Ctx Sig, (∀ c ∈ new ++ ctx, c.holds registry dt tv iv π) →
      ∃ ctx' ∈ [new ++ ctx], CaseExtends registry dt π ctx tv iv ctx' := fun new h =>
    ⟨_, List.mem_singleton_self _, .of_holds (fun _ hc => List.mem_append_right _ hc) h⟩
  have hafter : ∀ ctxs, kdBeforeKuAfter registry heads ctx t i j = some ctxs →
      ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
    intro ctxs h
    simp only [kdBeforeKuAfter] at h
    split at h
    case isFalse => simp at h
    case isTrue hku =>
    have hku' := logsKUAfter_sound hex (resolveN_ctxDefs_sound hex _) hku
    split at h
    · rename_i hkd
      simp only [Option.some.injEq] at h
      subst h
      exact hcase _ (kdBeforeKu_concluded hord hv hn henv hku'
        (concludesKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hkd))
    · split at h
      · rename_i hkd
        simp only [Option.some.injEq] at h
        subst h
        exact hcase _ (kdBeforeKu_inState hord hv hn henv hku'
          (holdsKDAfter_sound hex (resolveN_ctxDefs_sound hex _) hkd))
      · simp at h
  split at hred
  · rename_i hobs
    have ho := hex _ (List.contains_iff_mem.mp hobs)
    simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      evalT_actKU] at ho
    split at hred
    · rename_i hci
      simp only [Option.some.injEq] at hred
      subst hred
      have hc := hex _ (List.contains_iff_mem.mp hci)
      simp only [Constraint.holds, evalT_KD] at hc
      exact hcase _ (kdBeforeKu_concluded hord hv hn henv ho hc)
    · split at hred
      · rename_i hfi
        simp only [Option.some.injEq] at hred
        subst hred
        have hf := hex _ (List.contains_iff_mem.mp hfi)
        simp only [Constraint.holds, evalT_KD] at hf
        exact hcase _ (kdBeforeKu_inState hord hv hn henv ho hf)
      · exact hafter _ hred
  · exact hafter _ hred

end Arms

/-! ## One reduction over non-redundant traces -/

section Sound

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]
  (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry) (hrefs : ∀ r ∈ refs, r.SoundOn R.NonRedundant)
  (hext : ∀ r ∈ refs, r.ExtendsOn R.NonRedundant)
  [ReductionEvidence R] [ReductionEvidenceSound R]

include hrefs hext

/-- **A reduction over non-redundant traces has a case in the extending form**: on a valid trace
the criteria keep, from valuations under which the context holds with a provider assignment of
the trace, one of its cases has the context's ceilings at least and holds under valuations that
agree with them below the context's ceilings (`CaseExtends`).  The sources are certified over the
traces the criteria keep, in the extending form too, and a `solveFor` is asked to keep the term
ceiling (`solveFor_extends`). -/
theorem checkReductionR_caseExtends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {ctx : Ctx Sig} {r : Reduction Sig}
    {ctxs : List (Ctx Sig)} (hred : checkReductionR registry refs R.checkerData ctx r = some ctxs)
    (hceil : ∀ l r' x t, r = .solveFor l r' x t →
      ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx')
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  by_cases hk : r.needsNonRedundant = true
  · cases r with
    | kuImplicit t j =>
        cases hk : checkKuImplicitReduction registry (ReductionEvidence.transparent (R := R)) ctx
            t j with
        | some cs =>
            have hred' : (some cs : Option (List (Ctx Sig))) = some ctxs := by
              simpa [checkReductionR, RedundancyCriteria.checkerData, hk] using hred
            exact kuImplicit_extends (ReductionEvidence.transparent (R := R))
              ReductionEvidenceSound.transparent_sound hv hn (hk.trans hred') henv
        | none =>
            have hred' : checkKuUnionReduction registry (ReductionEvidence.unions (R := R)) ctx
                t j = some ctxs := by
              simpa [checkReductionR, RedundancyCriteria.checkerData, hk] using hred
            exact kuUnion_extends (ReductionEvidence.unions (R := R))
              ReductionEvidenceSound.unions_sound hv hn hred' henv
    | kuUnique t i j =>
        exact kuUnique_extends ReductionEvidenceSound.kuUnique_sound hv hn hred henv
    | kdUnique t i j =>
        exact kdUnique_extends ReductionEvidenceSound.kdUnique_sound hv hn hred henv
    | kdBeforeKu t i j =>
        exact kdBeforeKu_extends ReductionEvidenceSound.kdBeforeKu_sound hv hn hred henv
    | _ => simp [Reduction.needsNonRedundant] at hk
  · rw [checkReductionR_eq registry refs R.checkerData (by simpa using hk)] at hred
    exact checkReduction_caseExtendsOn registry refs hrefs hext hv.1 hv.2 hn hπ hred hceil henv

/-- **Reduction soundness over non-redundant traces in the extending form**: on a valid trace the
criteria keep, valuations under which the context holds, with a provider assignment of the trace,
extend to valuations under which one of the cases holds, with the same provider assignment; the
two agree below the context's ceilings. -/
theorem checkReductionR_extends {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hπ : Providers dt π) {ctx : Ctx Sig} {r : Reduction Sig}
    {ctxs : List (Ctx Sig)} (hred : checkReductionR registry refs R.checkerData ctx r = some ctxs)
    (hceil : ∀ l r' x t, r = .solveFor l r' x t →
      ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx')
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π :=
  let ⟨ctx', hmem, _, _, h⟩ :=
    checkReductionR_caseExtends registry refs R hrefs hext hv hn hπ hred hceil henv
  ⟨ctx', hmem, h⟩

end Sound

/-- **Reduction soundness over every trace in the extending form**: with the data of no criteria,
for sources certified over every trace, in the extending form over every trace too. -/
theorem checkReductionR_extends_all (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    (hext : ∀ r ∈ refs, r.ExtendsOn fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hπ : Providers dt π)
    {ctx : Ctx Sig} {r : Reduction Sig} {ctxs : List (Ctx Sig)}
    (hred : checkReductionR registry refs
      (RedundancyCriteria.none (registry := registry)).checkerData ctx r = some ctxs)
    (hceil : ∀ l r' x t, r = .solveFor l r' x t →
      ∀ ctx' ∈ ctxs, ctxTermCeil ctx ≤ ctxTermCeil ctx')
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, ∃ tv' iv',
      (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ x ∈ ctx', x.holds registry dt tv' iv' π :=
  checkReductionR_extends registry refs RedundancyCriteria.none
    (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) hext hv trivial hπ hred hceil henv

end Tamalean.Core.Refutation.Checker
