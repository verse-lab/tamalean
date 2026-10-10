import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
import Tamalean.Core.Proof.Constraints.Extending

/-!
# The checker's reductions, in the extending form: the arms that keep the valuation

Most reductions add constraints that hold under the valuations that realize the context: an
equation the realization has, a case of a disjunction or of an equality, an ordering.  Each such
case keeps every constraint of the context, so it is in the extending form with the context's own
valuations (`CaseExtends.of_holds`).  The proofs follow those of the existential form
(`checkReduction_soundOn` and the arms' own theorems), with the case's valuations named.

The arms that add a slot or a metavariable, and those that add a node, are in
`RefutationCheckerExtendsNodes.lean`, with the dispatch.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

section Keep

variable {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
  {ctxs : List (Ctx Sig)} {tv : Sig.TermValuation} {iv : TimeValuation}

/-- An equation of two slots holds where the realization puts them at one time point. -/
theorem eqIdx_holds_of_eq {i j : TimeMetaId} (h : iv i = iv j) :
    (Constraint.eqIdx i j : Constraint Sig).holds registry dt tv iv π :=
  Constraint.eqIdx_holds h

/-! ## Formulas -/

/-- **`decomposeFormula`, extending the valuation**: a conjunction holds with both its parts, a
disjunction with one of them. -/
theorem decomposeFormula_extends {phi : NNFFormula Sig}
    (hred : checkDecomposeFormula ctx phi = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkDecomposeFormula] at hred
  split_ifs at hred with hm
  have hm' : Constraint.formula phi ∈ ctx := by simpa using hm
  cases phi with
  | and left right =>
      simp only [Option.some.injEq] at hred
      subst hred
      have hab : left.evalT registry.theory dt tv iv ∧ right.evalT registry.theory dt tv iv :=
        henv _ hm'
      refine ⟨_, List.mem_singleton_self _, .append henv fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hab.1
      · exact hab.2
  | or left right =>
      simp only [Option.some.injEq] at hred
      subst hred
      rcases (henv _ hm' : left.evalT registry.theory dt tv iv ∨
          right.evalT registry.theory dt tv iv) with hl | hr
      · exact ⟨_, List.mem_cons_self .., .cons henv hl⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons henv hr⟩
  | tt | ff | atom _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ => simp at hred

/-! ## Equations -/

/-! ## What the context records of one step -/

/-- **`stepActionEq`, extending the valuation**: two observed actions at one step of a rule with
one action pattern for both are one action, whose argument equations hold. -/
theorem stepActionEq_extends (htr : registry.DetailedTraces dt) {A₁ A₂ : GActionPattern Sig}
    (hred : checkStepActionEqReduction registry ctx A₁ A₂ = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkStepActionEqReduction] at hred
  cases hhd₁ : (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A₁ then some slot else none
      | _ => none).head? with
  | none => erw [hhd₁] at hred; simp at hred
  | some s =>
    erw [hhd₁] at hred
    cases hhd₂ : (ctx.expand.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) => if A' = A₂ then some slot else none
        | _ => none).head? with
    | none => erw [hhd₂] at hred; simp at hred
    | some t =>
      erw [hhd₂] at hred
      by_cases heqc : (decide (s = t)
          || ctx.contains (.formula (.atom true (.tEq s t)))
          || ctx.contains (.formula (.atom true (.tEq t s)))) = true
      · simp only [ite_eq_left heqc] at hred
        cases hhdr : (ctx.expand.filterMap fun c => match c with
            | .ruleAt r u => if u = s ∨ u = t then some (r, u) else none
            | _ => none).head? with
        | none => erw [hhdr] at hred; simp at hred
        | some ru =>
          obtain ⟨r, u⟩ := ru
          erw [hhdr] at hred
          by_cases huniq : uniqueEmitterPair registry r A₁ A₂ = true
          · simp only [ite_eq_left huniq] at hred
            cases heqs : actionArgEquations A₁ A₂ with
            | none => rw [heqs] at hred; simp at hred
            | some equations =>
              rw [heqs] at hred
              simp only [Option.some.injEq] at hred
              subst hred
              have hobs₁ : dt.actionAtIdx (A₁.evalT registry.theory tv) (iv s) :=
                hview _ (observed_slot_mem hhd₁)
              have hobs₂ : dt.actionAtIdx (A₂.evalT registry.theory tv) (iv t) :=
                hview _ (observed_slot_mem hhd₂)
              have hst : iv s = iv t := by
                simp only [Bool.or_eq_true] at heqc
                rcases heqc with (h | h) | h
                · rw [of_decide_eq_true h]
                · have hmem := henv _ (by
                    simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
                  simpa [Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT] using hmem
                · have hmem := henv _ (by
                    simpa only [List.contains_eq_mem, decide_eq_true_eq] using h)
                  exact (by simpa [Constraint.holds, NNFFormula.evalT,
                    FormulaAtom.evalT] using hmem : iv t = iv s).symm
              obtain ⟨hrmem, hu⟩ := ruleAt_pair_mem hhdr
              obtain ⟨hulen, hurule⟩ := hview _ hrmem
              obtain ⟨hlen₁, hmemL₁raw⟩ := hobs₁
              have htheory₁ := registry.step_theory htr hlen₁
              have hmemL₁ : A₁.evalT registry.theory tv ∈ (dt[iv s]'hlen₁).label := by
                simpa [GActionPattern.evalT, htheory₁,
                  registry.theory.normAction_idempotent] using hmemL₁raw
              have hidx : iv s = iv u := by
                rcases hu with rfl | rfl
                · rfl
                · exact hst
              have hrules : (dt[iv s]'hlen₁).lawfulRule = r := by
                rw [step_eq_of_idx_eq dt hlen₁ hulen hidx]
                exact hurule
              have hmemL₂ : A₂.evalT registry.theory tv ∈ (dt[iv s]'hlen₁).label := by
                obtain ⟨hlen₂, hm₂raw⟩ := hobs₂
                have htheory₂ := registry.step_theory htr hlen₂
                have hm₂ : A₂.evalT registry.theory tv ∈ (dt[iv t]'hlen₂).label := by
                  simpa [GActionPattern.evalT, htheory₂,
                    registry.theory.normAction_idempotent] using hm₂raw
                rw [step_eq_of_idx_eq dt hlen₁ hlen₂ hst]
                exact hm₂
              rw [GStep.mem_label] at hmemL₁ hmemL₂
              obtain ⟨ap₁, hap₁, he₁⟩ := hmemL₁
              obtain ⟨ap₂, hap₂, he₂⟩ := hmemL₂
              have he₁' : ap₁.evalT registry.theory (dt[iv s]'hlen₁).valuation =
                  A₁.evalT registry.theory tv := by
                simpa [htheory₁] using he₁
              have he₂' : ap₂.evalT registry.theory (dt[iv s]'hlen₁).valuation =
                  A₂.evalT registry.theory tv := by
                simpa [htheory₁] using he₂
              have hcl₁ : registry.theory.clashAction ap₁ A₁ = false := by
                by_contra hcl
                simp only [Bool.not_eq_false] at hcl
                exact registry.theory.clashAction_sound hcl _ tv he₁'
              have hcl₂ : registry.theory.clashAction ap₂ A₂ = false := by
                by_contra hcl
                simp only [Bool.not_eq_false] at hcl
                exact registry.theory.clashAction_sound hcl _ tv he₂'
              simp only [uniqueEmitterPair, Bool.and_eq_true, decide_eq_true_eq] at huniq
              obtain ⟨hle, hfeq⟩ := huniq
              have hm₁ : ap₁ ∈ r.rule.actions.filter
                  (fun ap => !registry.theory.clashAction ap A₁) :=
                List.mem_filter.mpr ⟨hrules ▸ hap₁, by simp [hcl₁]⟩
              have hm₂ : ap₂ ∈ r.rule.actions.filter
                  (fun ap => !registry.theory.clashAction ap A₁) := by
                rw [hfeq]
                exact List.mem_filter.mpr ⟨hrules ▸ hap₂, by simp [hcl₂]⟩
              have hap : ap₁ = ap₂ := eq_of_mem_length_le_one hle hm₁ hm₂
              have hAeq : A₁.evalT registry.theory tv = A₂.evalT registry.theory tv := by
                rw [← he₁', ← he₂', hap]
              refine ⟨_, List.mem_singleton.mpr rfl, .append henv fun c hc => ?_⟩
              obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
              simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT,
                FormulaAtom.evalT]
              exact actionArgEquations_soundT registry.theory heqs hAeq e hemem
          · simp only [ite_eq_right huniq] at hred
            exact absurd hred (by simp)
      · simp only [ite_eq_right heqc] at hred
        exact absurd hred (by simp)

/-! ## Rewriting along an equation -/

/-- **`rewriteObserved`, extending the valuation**: an observed action with `src` replaced by
`dst`, for a context equation between them, is the same action. -/
theorem rewriteObserved_extends (htr : registry.DetailedTraces dt) {A : GActionPattern Sig}
    {src dst : Sig.GTermPattern}
    (hred : checkRewriteObservedReduction ctx A src dst = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkRewriteObservedReduction] at hred
  cases hhd : (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
      | _ => none).head? with
  | none => erw [hhd] at hred; simp at hred
  | some slot =>
    erw [hhd] at hred
    by_cases hcond : (ctx.contains (Constraint.eqTerm src dst)
        || ctx.contains (Constraint.eqTerm dst src)) = true
    · simp only [ite_eq_left hcond, Option.some.injEq] at hred
      subst hred
      have hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot) :=
        hview _ (observed_slot_mem hhd)
      have heq := eqTerm_mem_sound registry henv hcond
      refine ⟨_, List.mem_singleton.mpr rfl, .cons henv ?_⟩
      simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
      rw [GActionPattern.evalT_replaceP registry.theory heq A]
      exact hobs
    · simp only [ite_eq_right hcond] at hred
      exact absurd hred (by simp)

/-- **`rewriteFact`, extending the valuation**: a reachable fact with `src` replaced by `dst`, for
a context equation between them, is the same fact. -/
theorem rewriteFact_extends (htr : registry.DetailedTraces dt) {F : GFactPattern Sig}
    {src dst : Sig.GTermPattern}
    (hred : checkRewriteFactReduction ctx F src dst = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkRewriteFactReduction] at hred
  cases hhd : consumedSlot? F ctx.expand with
  | none => rw [hhd] at hred; simp at hred
  | some slot =>
    rw [hhd] at hred
    by_cases hcond : (ctx.contains (Constraint.eqTerm src dst)
        || ctx.contains (Constraint.eqTerm dst src)) = true
    · simp only [ite_eq_left hcond, Option.some.injEq] at hred
      subst hred
      obtain ⟨state, hsteps, hmem⟩ := hview _ (consumedSlot?_mem hhd)
      have heq := eqTerm_mem_sound registry henv hcond
      refine ⟨_, List.mem_singleton.mpr rfl, .cons henv ⟨state, hsteps, ?_⟩⟩
      rw [GFactPattern.evalT_replaceP registry.theory heq F]
      exact hmem
    · simp only [ite_eq_right hcond] at hred
      exact absurd hred (by simp)

/-! ## Collisions of fresh names -/

/-- **`freshUnique`, extending the valuation**: two steps that consume one fresh name are one
(`fresh_consumed_unique`). -/
theorem freshUnique_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {nPat : Sig.GTermPattern}
    (hred : checkFreshUniqueReduction registry ctx nPat = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkFreshUniqueReduction] at hred
  by_cases hwfB : RegistryEvidence.frFromFresh (registry := registry) = true
  · rw [ite_eq_left hwfB] at hred
    have hfslots : ∀ u, u ∈ (ctx.expand.filterMap fun c => match c with
        | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
        | _ => none) → Constraint.holds registry dt tv iv π (.frPremise nPat u) := by
      intro u hu
      rw [List.mem_filterMap] at hu
      obtain ⟨c0, hc0mem, hc0eq⟩ := hu
      cases c0 with
      | frPremise n' s' =>
        by_cases hn : sameNonce registry ctx nPat n' = true
        · simp only [hn, ite_true, Option.some.injEq] at hc0eq
          subst hc0eq
          obtain ⟨hl, hm⟩ := hview _ hc0mem
          refine ⟨hl, ?_⟩
          have hval := sameNonce_sound registry henv hn
          simpa [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
            GFactPattern.eval, hval] using hm
        · simp only [hn] at hc0eq; exact absurd hc0eq (by simp)
      | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
      | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _
      | irreducible _ => simp at hc0eq
    by_cases hne : ((slotPairs (ctx.expand.filterMap fun c => match c with
        | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
        | _ => none)).filter (fun p => p.1 != p.2)).isEmpty = true
    · erw [ite_eq_left hne] at hred; exact absurd hred (by simp)
    · erw [ite_eq_right hne] at hred
      simp only [Option.some.injEq] at hred
      subst hred
      refine ⟨_, List.mem_singleton.mpr rfl, .append henv fun c hc => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      have hpp := slotPairs_mem (List.mem_of_mem_filter hp)
      obtain ⟨hsl, hsmem'⟩ := hfslots p.1 hpp.1
      obtain ⟨htl, htmem'⟩ := hfslots p.2 hpp.2
      have hsmem : GFact.Fr (registry.theory.normTerm (nPat.eval tv)) ∈
          filterLinear (dt[iv p.1]'hsl).premise := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFact.mapTerms, GFactPattern.eval] using hsmem'
      have htmem : GFact.Fr (registry.theory.normTerm (nPat.eval tv)) ∈
          filterLinear (dt[iv p.2]'htl).premise := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFact.mapTerms, GFactPattern.eval] using htmem'
      exact eqIdx_holds_of_eq (fresh_consumed_unique (RegistryEvidence.frFromFresh_sound hwfB)
        htr hfu hsl htl hsmem htmem)
  · simp only [Bool.not_eq_true] at hwfB
    rw [ite_eq_right (by simp [hwfB])] at hred; simp at hred

/-- The slots the `observed A ·` scan of the expansion lists are observations of `A`. -/
private theorem observed_scan_mem {A : GActionPattern Sig} {u : TimeMetaId}
    (hu : u ∈ (ctx.expand.filterMap fun c => match c with
      | .formula (.atom true (.action A' slot)) => if A' = A then some slot else none
      | _ => none)) :
    Constraint.observed A u ∈ ctx.expand := by
  rw [List.mem_filterMap] at hu
  obtain ⟨c0, hc0mem, hc0eq⟩ := hu
  cases c0 with
  | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _
  | irreducible _ => simp at hc0eq
  | formula phi =>
    cases phi with
    | atom pol a =>
      cases pol with
      | false => simp at hc0eq
      | true =>
        cases a with
        | tLt _ _ | tEq _ _ | mEq _ _ => simp at hc0eq
        | action A' s' =>
          by_cases hA : A' = A
          · subst hA
            simp only [ite_true, Option.some.injEq] at hc0eq
            subst hc0eq
            exact hc0mem
          · simp only [ite_eq_right hA] at hc0eq
            exact absurd hc0eq (by simp)
    | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ => simp at hc0eq

/-- **`chainUnique`, extending the valuation**: two observations of `A` consuming the top of a
certified linear lineage from one fresh name are one step (`chainCollisionCS_sound`). -/
theorem chainUnique_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {A : GActionPattern Sig} {nPat : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (hred : checkChainUniqueReduction registry ctx A nPat chain off = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkChainUniqueReduction] at hred
  by_cases hgate : (RegistryEvidence.frFromFresh (registry := registry)
      && decide (metaCeil A.metas ≤ off)
      && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
      && chainLinks registry nPat chain
      && actionConsumesFactCheckCS registry A (chainTop nPat chain) off) = true
  · rw [ite_eq_left hgate] at hred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
    obtain ⟨⟨⟨⟨hwfB, hoffA⟩, hnoff⟩, hlinks⟩, hca⟩ := hgate
    split at hred
    · next s rest hfl =>
      split at hred
      · simp at hred
      · next t hht =>
        simp only [Option.some.injEq] at hred
        subst hred
        have htin : t ∈ rest.filter (· ≠ s) := List.mem_of_mem_head? hht
        have hs : s ∈ s :: rest := List.mem_cons_self
        have ht : t ∈ s :: rest := List.mem_cons_of_mem _ (List.mem_of_mem_filter htin)
        rw [← hfl] at hs ht
        have hoaT : dt.actionAtIdx (A.evalT registry.theory tv) (iv s) :=
          hview _ (observed_scan_mem hs)
        have hobT : dt.actionAtIdx (A.evalT registry.theory tv) (iv t) :=
          hview _ (observed_scan_mem ht)
        exact ⟨_, List.mem_singleton.mpr rfl, .cons henv (eqIdx_holds_of_eq
          (chainCollisionCS_sound registry (RegistryEvidence.frFromFresh_sound hwfB)
            hoffA hoffA hnoff hlinks hca hca htr hfu tv hoaT hobT))⟩
    · simp at hred
  · rw [ite_eq_right hgate] at hred
    exact absurd hred (by simp)

end Keep

end Tamalean.Core.Refutation.Checker
