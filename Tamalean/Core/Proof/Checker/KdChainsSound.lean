import Tamalean.Engine.Proof.Checker.KdChains
import Tamalean.Core.Normalized.DeconChain
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound

/-!
# Where a `KD` comes from: the proofs

The soundness of the reduction on chains of deconstruction steps (`KdChains.lean`), on every
trace of the registry: no hypothesis on fresh names, and none on redundancy.

It is proved in the form that **extends the valuation**: from a valuation under which the
context holds, a valuation that agrees with it below the context's ceilings (`ctxTermCeil`,
`ctxSlotCeil`) and under which the branch holds (`kdSource_extends`).  The checker needs less,
that the branch is realized by some valuation (`checkKdSourceReduction_sound`, a corollary).
The stronger form is for a use on a part of a context: what it gives then holds together with
the rest of the context, under the one valuation.

* `stepRecord_holds`: the record of a step holds at a step of its rule, under a valuation that
  gives the instance;
* `kdSource_extends`: a `KD` in a state is the end of a chain from a received output
  (`kdChain_of_inState`, which needs that only `irecv` and deconstruction rules conclude `KD`);
  the new slot is the receiving step's position and the new metavariable the output.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## The record of a step -/

/-- What the record of the premises holds: each of its constraints is one of the premises, as a
premise of the step or as a fact in the state there. -/
theorem mem_premiseRecord {σ : TermMetaId → Sig.GTermPattern} {linked : List Nat}
    {d : TimeMetaId} :
    ∀ {i : Nat} {Ps : List (GFactPattern Sig)} {x : Constraint Sig},
      x ∈ premiseRecord σ linked d i Ps →
        ∃ P ∈ Ps, x = .premiseAt (P.subst σ) d ∨ x = .factInState (P.subst σ) d
  | _, [], _, h => by simp [premiseRecord] at h
  | i, P :: Ps, x, h => by
      simp only [premiseRecord, List.mem_append] at h
      rcases h with h | h
      · refine ⟨P, List.mem_cons_self .., ?_⟩
        split at h
        · exact .inl (List.mem_singleton.mp h)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact .inr rfl
          · exact .inl rfl
      · obtain ⟨P', hP', hx⟩ := mem_premiseRecord h
        exact ⟨P', List.mem_cons_of_mem _ hP', hx⟩

/-- **The record of a step holds at a step of its rule**, under a valuation that gives the
instance: one under which each premise and each conclusion of the rule, with `σ` for its
parameters, has the value it has at the step. -/
theorem stepRecord_holds (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (σ : TermMetaId → Sig.GTermPattern) (linked : List Nat) (d : TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation) {j : Nat} (hj : j < dt.length)
    (hivd : iv d = j) {s₁ : GState Sig} (hpre : GSteps registry initialState (dt.take j) s₁)
    (hprem : ∀ f ∈ (dt[j]'hj).premise, f ∈ s₁)
    (hσ : ∀ P, P ∈ (dt[j]'hj).lawfulRule.rule.premises ∨
        P ∈ (dt[j]'hj).lawfulRule.rule.conclusions →
      (P.subst σ).evalT registry.theory tv = P.evalT (dt[j]'hj).theory (dt[j]'hj).valuation) :
    ∀ x ∈ stepRecord (dt[j]'hj).lawfulRule σ linked d, x.holds registry dt tv iv := by
  subst hivd
  intro x hx
  simp only [stepRecord, List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | hx | ⟨C, hC, rfl⟩
  · exact ⟨hj, rfl⟩
  · obtain ⟨P, hP, rfl | rfl⟩ := mem_premiseRecord hx
    · exact ⟨hj, by rw [hσ P (.inl hP)]; exact GStep.mem_premise.mpr ⟨P, hP, rfl⟩⟩
    · exact ⟨s₁, hpre, by
        rw [hσ P (.inl hP)]
        exact hprem _ (GStep.mem_premise.mpr ⟨P, hP, rfl⟩)⟩
  · exact ⟨hj, by rw [hσ C (.inr hC)]; exact GStep.mem_conclusion.mpr ⟨C, hC, rfl⟩⟩

/-! ## Where a `KD` comes from -/

/-- **`kdSource`, extending the valuation**: on a trace of a registry in which only `irecv` and
deconstruction rules conclude `KD` (`kdFromOutputsB`), a valuation under which the context
holds, with a `KD u` in the state at `#s`, extends to one under which the branch holds: the new
metavariable is the output received, the new slot the step that received it.  The two agree
below the context's ceilings. -/
theorem kdSource_extends (registry : GRuleRegistry Sig) (hB : registry.kdFromOutputsB = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {ctx : Ctx Sig}
    {u : Sig.GTermPattern} {s : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    (hmem : Constraint.factInState (.KD u) s ∈ ctx) :
    ∃ tv' iv', (∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m) ∧
      (∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x) ∧
      ∀ c ∈ kdSourceBranch ctx u s, c.holds registry dt tv' iv' := by
  -- the `KD` in the state at `#s` ends a chain from a received output `o`, at the step `c₀`
  obtain ⟨st, hst, hkd⟩ := henv _ hmem
  rw [evalT_KD] at hkd
  obtain ⟨c₀, o, k, hc₀, hks, hir, hout, hchain⟩ := kdChain_of_inState hB htr _ hst hkd
  have htheory := registry.step_theory htr hc₀
  -- the output is the value of `irecv`'s parameter at that step, so it is normalized
  have hval : registry.theory.normTerm ((dt[c₀]'hc₀).valuation AttackerRules.x_id) = o := by
    obtain ⟨fp, hfp, hev⟩ := GStep.mem_premise.mp hout
    rw [hir] at hfp
    simp only [AttackerRules.irecv, List.mem_singleton] at hfp
    subst hfp
    rw [htheory, evalT_Out, GTermPattern.eval_metaVar] at hev
    exact GFact.Out.inj hev
  have ho : registry.theory.normTerm o = o := by
    rw [← hval, registry.theory.normTerm_idempotent]
  -- the new metavariable is the output, the new slot the receiving step
  obtain ⟨tv', htv'⟩ : ∃ tv' : Sig.TermValuation,
      tv' = fun id => if id = ⟨ctxTermCeil ctx⟩ then o else tv id := ⟨_, rfl⟩
  obtain ⟨iv', hiv'⟩ : ∃ iv' : TimeValuation,
      iv' = fun x => if x = ⟨ctxSlotCeil ctx⟩ then c₀ else iv x := ⟨_, rfl⟩
  have htvm : tv' ⟨ctxTermCeil ctx⟩ = o := by
    rw [htv']
    exact ite_eq_left rfl
  have hivc : iv' ⟨ctxSlotCeil ctx⟩ = c₀ := by
    rw [hiv']
    exact ite_eq_left rfl
  have htv : ∀ m : TermMetaId, m.val < ctxTermCeil ctx → tv' m = tv m := by
    intro m hm
    have hne : m ≠ ⟨ctxTermCeil ctx⟩ := fun heq => by
      rw [heq] at hm
      exact Nat.lt_irrefl _ hm
    rw [htv']
    exact ite_eq_right hne
  have hiv : ∀ x : TimeMetaId, x.val < ctxSlotCeil ctx → iv' x = iv x := by
    intro x hx
    have hne : x ≠ ⟨ctxSlotCeil ctx⟩ := fun heq => by
      rw [heq] at hx
      exact Nat.lt_irrefl _ hx
    rw [hiv']
    exact ite_eq_right hne
  refine ⟨tv', iv', htv, hiv, ?_⟩
  have hivs : iv' s = iv s := hiv s (slot_lt_ctxSlotCeil hmem (by simp [Constraint.timeMetas]))
  have hu : registry.theory.normTerm (u.eval tv') = registry.theory.normTerm (u.eval tv) := by
    rw [GTermPattern.eval_congr u fun id hid =>
      htv id (le_ctxTermCeil_of_mem hmem (by simpa [Constraint.termMetas] using hid))]
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s₁, _, hpre, htrans⟩ := hsteps.decompose hc₀
  intro x hx
  simp only [kdSourceBranch, recvRecord, Bool.false_eq_true, ↓reduceIte, List.mem_append,
    List.mem_singleton] at hx
  rcases hx with ((hx | rfl) | rfl) | hx
  · -- the receiving step's record: `Out ?t` and `KD ?t` are the step's `Out o` and `KD o`
    rw [← hir] at hx
    refine stepRecord_holds registry _ _ _ tv' iv' hc₀ hivc hpre htrans.premise_avail
      (fun P hP => ?_) x hx
    rw [hir] at hP
    simp only [AttackerRules.irecv, List.mem_singleton] at hP
    rcases hP with rfl | rfl
    · simp only [GFactPattern.subst, GTermPattern.subst_metaVar, evalT_Out,
        GTermPattern.eval_metaVar, htvm, ho, htheory, hval]
    · simp only [GFactPattern.subst, GTermPattern.subst_metaVar, evalT_KD,
        GTermPattern.eval_metaVar, htvm, ho, htheory, hval]
  · -- the receiving step comes before `#s`
    simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    rw [hivc, hivs]
    exact Nat.lt_of_le_of_lt hchain.le hks
  · -- the chain from the output to the `KD` of the state
    simp only [Constraint.holds, GTermPattern.evalT, GTermPattern.eval_metaVar, htvm, ho, hu,
      hivs]
    rw [hivc]
    exact ⟨k, hchain, hks⟩
  · exact (Constraint.holds_congr registry dt iv' x
        (fun id hid => htv id (le_ctxTermCeil_of_mem hx hid))).mpr
      ((Constraint.holds_congr_iv registry dt tv x
        (fun y hy => hiv y (slot_lt_ctxSlotCeil hx hy))).mpr (henv x hx))

/-- **`kdSource` is sound on every trace of a registry in which only `irecv` and deconstruction
rules conclude `KD`** (`kdFromOutputsB`): a context realized on such a trace stays realized with
the receiving step, its output and the chain from it (`kdSource_extends`). -/
theorem checkKdSourceReduction_sound (registry : GRuleRegistry Sig) {enabled : Bool}
    (hev : enabled = true → registry.kdFromOutputsB = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (ctx : Ctx Sig)
    (u : Sig.GTermPattern) (s : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKdSourceReduction enabled ctx u s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkKdSourceReduction] at hred
  split at hred
  case isFalse => simp at hred
  case isTrue hg =>
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨tv', iv', -, -, h⟩ := kdSource_extends registry (hev hg.1) htr henv hg.2
  exact ⟨_, List.mem_singleton_self _, tv', iv', h⟩

end Tamalean.Core.Refutation.Checker
