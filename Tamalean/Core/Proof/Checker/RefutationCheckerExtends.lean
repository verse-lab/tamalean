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

/-- **`instantiate`, extending the valuation**: the residual of the instantiated universal holds
under the context's valuations (`instantiateE_sound`). -/
theorem instantiate_extends (htr : registry.DetailedTraces dt) (hπ : Providers dt π)
    {φ : NNFFormula Sig} {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hred : checkInstantiateReduction registry ctx φ σ ρ = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkInstantiateReduction] at hred
  split_ifs at hred with hm
  have hφ : φ.evalT registry.theory dt tv iv := henv (.formula φ) (by simpa using hm)
  have hdefs := ctxDefs_sound registry henv
  have hview := Ctx.expand_holds htr henv
  split at hred
  · rename_i hres
    exact absurd (instantiateE_sound registry dt hres tv iv hdefs hπ hview hφ)
      (by simp [NNFFormula.evalT])
  · rename_i ψ _ hres
    simp only [Option.some.injEq] at hred
    subst hred
    exact ⟨_, List.mem_singleton_self _,
      .cons henv (instantiateE_sound registry dt hres tv iv hdefs hπ hview hφ)⟩
  · simp at hred

/-- **`splitNotBefore`, extending the valuation**: two time points one of which is not before
the other are one, or in the other order. -/
theorem splitNotBefore_extends {i j : TimeMetaId}
    (hred : checkSplitNotBeforeReduction ctx i j = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkSplitNotBeforeReduction] at hred
  split_ifs at hred with hmem
  simp only [Option.some.injEq] at hred
  subst hred
  have hnot : ¬ iv i < iv j := by
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using
      henv _ (List.contains_iff_mem.mp hmem)
  by_cases heq : iv i = iv j
  · exact ⟨_, List.mem_cons_self .., .cons henv (eqIdx_holds_of_eq heq)⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons henv ?_⟩
    have hlt : iv j < iv i := by omega
    simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlt

/-! ## Equations -/

/-- **`splitEq`, extending the valuation**: excluded middle on `?a = ?b` modulo the theory; in
the equal case, the restated facts hold (`copyWith_holds`). -/
theorem splitEq_extends (htr : registry.DetailedTraces dt) {a b : TermMetaId}
    (hred : checkSplitEqReduction ctx a b = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkSplitEqReduction] at hred
  split_ifs at hred
  simp only [Option.some.injEq] at hred
  subst hred
  by_cases hab : registry.theory.normTerm (tv a) = registry.theory.normTerm (tv b)
  · refine ⟨_, List.mem_cons_self .., .append henv fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        GTheory.TermEq] using hab
    · obtain ⟨c0, hc0, hcopy⟩ := List.mem_filterMap.mp hc
      exact copyWith_holds registry hab (hview c0 hc0) hcopy
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons henv ?_⟩
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using hab

/-- **`splitAtoms`, extending the valuation**: the valuation identifies the nonces of `l = r` in
one of the fitting ways (`fittingAssignments_sound`), whose case holds. -/
theorem splitAtoms_extends (htr : registry.DetailedTraces dt) {l r : Sig.GTermPattern}
    (hred : checkSplitAtomsReduction registry ctx l r = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkSplitAtomsReduction] at hred
  split_ifs at hred with hmem
  have hdefs := ctxDefs_sound registry henv
  set defs := ctxDefs registry.theory ctx
  set n := defs.length + 1
  cases hfa : fittingAssignments registry.theory defs n (negEqs ctx)
      (freshMetasR defs n ctx.expand)
      (resolveN defs n l) (resolveN defs n r) with
  | none => rw [hfa] at hred; simp at hred
  | some As =>
      rw [hfa] at hred
      simp only [Option.map_some, Option.some.injEq] at hred
      subst hred
      simp only [List.any_eq_true, decide_eq_true_eq] at hmem
      obtain ⟨p, hp, rfl⟩ := hmem
      have hpair := ctxEqPairs_sound registry henv _ hp
      obtain ⟨A, hA, hApairs, hAreps⟩ := fittingAssignments_sound registry.theory tv hdefs n
        (negEqs_sound registry henv) (freshMetasR_sound registry hview hdefs n)
        (by rw [resolveN_sound registry.theory tv hdefs n,
              resolveN_sound registry.theory tv hdefs n]
            exact hpair) hfa
      refine ⟨assignmentBranch ctx A, List.mem_map_of_mem hA,
        .of_holds (fun c hc => by simp [assignmentBranch, hc]) fun c hc => ?_⟩
      simp only [assignmentBranch, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_flatMap, List.mem_filterMap] at hc
      rcases hc with ((⟨q, ⟨hq, -⟩, rfl⟩ | ⟨c0, hc0, hcopy⟩) | ⟨a, ha, b, ⟨hb, hlt⟩, rfl⟩) | hc
      · simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
          GTheory.TermEq] using hApairs q hq
      · exact copyAssigned_holds registry hApairs (hview c0 hc0) hcopy
      · have hne : a ≠ b := by
          intro h; subst h; simp at hlt
        have := hAreps a (mem_repsOf.mp ha) b (mem_repsOf.mp hb) hne
        simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using this
      · exact henv c hc

/-- The equations of the arguments of two applications of one symbol under the gate hold, when
the equation of the applications does. -/
private theorem decompose_args_holds {f : Sig.FunSym} {as bs : List Sig.GTermPattern}
    (hgate : sharpTermGate registry (.func f as) = true)
    (heq : registry.theory.TermEq ((GTermPattern.func f as).eval tv)
      ((GTermPattern.func f bs).eval tv)) :
    ∀ x ∈ (as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2),
      x.holds registry dt tv iv π := by
  have hargs := sharpTermGate_decompose hgate tv heq
  intro c hc
  obtain ⟨e, hemem, rfl⟩ := List.mem_map.mp hc
  simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
  exact zip_apply_eq_of_map_eq _ _ as bs hargs e.1 e.2 hemem

/-- **`decomposeResolved`, extending the valuation**: the substituted sides are equal modulo the
theory (`resolveN_sound`); their arguments are, or the equation of the two holds. -/
theorem decomposeResolved_extends {lhs rhs : Sig.GTermPattern}
    (hred : decomposeResolved registry ctx lhs rhs = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [decomposeResolved] at hred
  split_ifs at hred with hcontains
  have hdefs := ctxDefs_sound registry henv
  have heq : registry.theory.TermEq
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        lhs).eval tv)
      ((resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        rhs).eval tv) := by
    have h := eqTerm_mem_sound registry henv hcontains
    unfold GTheory.TermEq at h ⊢
    rw [resolveN_sound registry.theory tv hdefs, resolveN_sound registry.theory tv hdefs]
    exact h
  have hone : ∀ l r : Sig.GTermPattern, registry.theory.TermEq (l.eval tv) (r.eval tv) →
      ∃ ctx' ∈ [Constraint.eqTerm l r :: ctx], CaseExtends registry dt π ctx tv iv ctx' :=
    fun l r hlr => ⟨_, List.mem_singleton_self _, .cons henv (by
      simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlr)⟩
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
    lhs = l at hred heq
  generalize resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
    rhs = r at hred heq
  cases l with
  | metaVar a =>
      simp only [Option.some.injEq] at hred
      subst hred
      exact hone _ _ heq
  | func f as =>
      cases r with
      | func g bs =>
          simp only at hred
          split_ifs at hred with hgate
          simp only [Option.some.injEq] at hred
          subst hred
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
          obtain ⟨hgate, rfl, _hlen⟩ := hgate
          exact ⟨_, List.mem_singleton_self _, .append henv (decompose_args_holds hgate heq)⟩
      | metaVar b =>
          simp only [Option.some.injEq] at hred
          subst hred
          exact hone _ _ heq
      | concrete _ => simp at hred
  | concrete t =>
      cases r with
      | metaVar b =>
          simp only [Option.some.injEq] at hred
          subst hred
          exact hone _ _ heq
      | func _ _ | concrete _ => simp at hred

/-- **`decomposeTermEq`, extending the valuation**: an equation of two applications of one symbol
under the gate has equal arguments; any other is read after the context's definitions
(`decomposeResolved_extends`). -/
theorem decomposeTermEq_extends {lhs rhs : Sig.GTermPattern}
    (hred : checkDecomposeTermEqReduction registry ctx lhs rhs = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkDecomposeTermEqReduction] at hred
  split at hred
  · rename_i f as g bs
    split_ifs at hred with hcond hfg
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true] at hcond
    obtain ⟨hgate, hcontains⟩ := hcond
    obtain ⟨rfl, _hlen⟩ := hfg
    exact ⟨_, List.mem_singleton_self _,
      .append henv (decompose_args_holds hgate (eqTerm_mem_sound registry henv hcontains))⟩
  · exact decomposeResolved_extends hred henv

/-- **`irreducibleEq`, extending the valuation**: the arguments of two irreducible applications
with one value agree. -/
theorem irreducibleEq_extends {l r p q : Sig.GTermPattern}
    (hred : checkIrreducibleEqReduction registry ctx l r p q = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  unfold checkIrreducibleEqReduction at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    at hg
  obtain ⟨⟨⟨hs, ⟨_, he, rfl⟩⟩, hpmem⟩, hqmem⟩ := hg
  have hdefs := ctxDefs_sound registry henv
  have hres := resolveN_sound registry.theory tv hdefs ((ctxDefs registry.theory ctx).length + 1)
  have hlr := ctxEqPairs_sound registry henv _ he
  match p, q, hred, hpmem, hqmem with
  | .func f as, .func g bs, hred, hpmem, hqmem =>
    simp only at hred
    split_ifs at hred with hc
    simp only [Option.some.injEq] at hred
    subst hred
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, -⟩, hlp⟩, hrq⟩ := hc
    have hpi : Irreducible registry.theory (.func f as) tv := henv _ hpmem
    have hqi : Irreducible registry.theory (.func f bs) tv := henv _ hqmem
    have hpq : (GTermPattern.func f as).eval (normVal registry.theory tv) =
        (GTermPattern.func f bs).eval (normVal registry.theory tv) := by
      rw [← hpi.normTerm_eval, ← hqi.normTerm_eval, ← hres (.func f as), ← hres (.func f bs),
        ← sameValue_sound registry.theory hs hlp tv, ← sameValue_sound registry.theory hs hrq tv,
        hres, hres]
      exact hlr
    simp only [GTermPattern.eval_func, GTerm.func.injEq, true_and] at hpq
    refine ⟨_, List.mem_singleton_self _, .append henv fun c hc => ?_⟩
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hc
    have := eq_of_mem_zip_of_map_eq (·.eval (normVal registry.theory tv)) hpq hab
    rw [eqTerm_holds_iff, ← normTerm_eval_normVal registry.theory tv a,
      ← normTerm_eval_normVal registry.theory tv b]
    exact congrArg registry.theory.normTerm this

/-- **`substitute`, extending the valuation**: its one case holds under the context's valuations
(`checkSubstituteReduction_iff`), and keeps the context's ceilings: a metavariable that leaves a
constraint is the substituted one, which stays in the defining equation.  The ceilings are
`substitute_ceil`'s, in `RefutationCheckerExtendsNodes.lean`. -/
theorem substitute_holds {x : TermMetaId} {t : Sig.GTermPattern}
    (hred : checkSubstituteReduction registry ctx x t = some ctxs)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, ∀ c ∈ ctx', c.holds registry dt tv iv π := by
  obtain ⟨ctx', rfl, hiff⟩ := checkSubstituteReduction_iff (π := π) (dt := dt) registry hred tv iv
  exact ⟨ctx', List.mem_singleton_self _, hiff.mpr henv⟩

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

/-- **`conclusionEq`, extending the valuation**: the step at `#s = #t` fired one rule instance,
whose only conclusion of `F`'s shape is both `F` and `G`. -/
theorem conclusionEq_extends (htr : registry.DetailedTraces dt) {F G : GFactPattern Sig}
    {s t : TimeMetaId} (hred : checkConclusionEqReduction ctx F G s t = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkConclusionEqReduction] at hred
  split_ifs at hred with hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hc
  obtain ⟨⟨hF, hG⟩, hst⟩ := hc
  split at hred
  · rename_i R eqs hR heqs
    split_ifs at hred with hlen
    simp only [Option.some.injEq] at hred
    subst hred
    have hivst : iv s = iv t := by
      rcases hst with rfl | hst
      · rfl
      · have h := henv _ hst
        unfold Constraint.eqIdx at h
        split_ifs at h <;>
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at h
        · exact h
        · exact h.symm
    obtain ⟨hs, hFmem⟩ := hview _ hF
    obtain ⟨ht, hGmem⟩ := hview _ hG
    obtain ⟨hs', hRule⟩ := hview _ (ruleAtSlot?_mem hR)
    have hstep : dt[iv t]'ht = dt[iv s]'hs := by simp only [hivst]
    rw [hstep] at hGmem
    have htheory := registry.step_theory htr hs
    rw [GStep.mem_conclusion] at hFmem hGmem
    obtain ⟨fp, hfp, hfpeq⟩ := hFmem
    obtain ⟨gp, hgp, hgpeq⟩ := hGmem
    rw [htheory] at hfpeq hgpeq
    have hR' : (dt[iv s]'hs).lawfulRule = R := hRule
    rw [hR'] at hfp hgp
    have hfpF : (sourceFactEquations fp F).isSome = true := by
      obtain ⟨e, he⟩ := sourceFactEquations_complete_of_evalT_eq registry.theory hfpeq
      simp [he]
    have hgpG : (sourceFactEquations gp G).isSome = true := by
      obtain ⟨e, he⟩ := sourceFactEquations_complete_of_evalT_eq registry.theory hgpeq
      simp [he]
    have hgpF := sourceFactEquations_isSome_of_shared (F := F) (G := G) (fp := gp)
      (by rw [heqs]; rfl) hgpG
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hfpx : fp ∈ R.rule.conclusions.filter
        (fun fp => (sourceFactEquations fp F).isSome) := List.mem_filter.mpr ⟨hfp, hfpF⟩
    have hgpx : gp ∈ R.rule.conclusions.filter
        (fun fp => (sourceFactEquations fp F).isSome) := List.mem_filter.mpr ⟨hgp, hgpF⟩
    rw [hx, List.mem_singleton] at hfpx hgpx
    have hFG : F.evalT registry.theory tv = G.evalT registry.theory tv := by
      rw [← hfpeq, ← hgpeq, hfpx, hgpx]
    refine ⟨_, List.mem_singleton_self _, .append henv fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have := sourceFactEquations_soundT registry.theory heqs hFG e he
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      GTheory.TermEq] using this
  · simp at hred

/-- **`instanceEq`, extending the valuation**: the two slots are one time point, whose step fires
one instance of the rule; two facts or actions recorded at them with one pattern of the rule for
both are that pattern's instance. -/
theorem instanceEq_extends (htr : registry.DetailedTraces dt) {s t : TimeMetaId}
    (hred : checkInstanceEqReduction registry ctx s t = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkInstanceEqReduction] at hred
  split_ifs at hred with hst
  have hiv : iv s = iv t := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rcases hst with rfl | hst
    · rfl
    · have hcls := slotClasses_sound registry henv
      have hs := classRep_sound hcls s.val
      have ht := classRep_sound hcls t.val
      rw [hst] at hs
      exact hs.symm.trans ht
  cases hR : (ruleAtSlot? ctx.expand s).orElse fun _ => ruleAtSlot? ctx.expand t with
  | none => rw [hR] at hred; simp at hred
  | some R =>
    rw [hR] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    obtain ⟨hs, hRule⟩ : ∃ h : iv s < dt.length, (dt[iv s]'h).lawfulRule = R := by
      cases hRs : ruleAtSlot? ctx.expand s with
      | some R' =>
          rw [hRs] at hR
          cases hR
          exact hview _ (ruleAtSlot?_mem hRs)
      | none =>
          rw [hRs] at hR
          obtain ⟨ht, hRule⟩ := hview _ (ruleAtSlot?_mem (slot := t) hR)
          exact ⟨hiv ▸ ht, by simpa only [hiv] using hRule⟩
    have htheory := registry.step_theory htr hs
    have hstep : ∀ ht : iv t < dt.length, dt[iv t]'ht = dt[iv s]'hs := fun _ => by
      simp only [hiv]
    have hsame : decide (s = t) = true → ∀ {α : Type} (f : TimeMetaId → List α), f t = f s :=
      fun h _ f => by rw [of_decide_eq_true h]
    refine ⟨_, List.mem_singleton_self _, .append henv fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    suffices h : registry.theory.TermEq (e.1.eval tv) (e.2.eval tv) by
      simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        GTheory.TermEq] using h
    unfold instanceEquations at he
    have hfacts : ∀ (pats : List (GFactPattern Sig)) (mem : GStep Sig → Multiset (GFact Sig))
        (xs ys : List (GFactPattern Sig)),
        (∀ f, f ∈ mem (dt[iv s]'hs) ↔
          ∃ fp ∈ pats, fp.evalT registry.theory (dt[iv s]'hs).valuation = f) →
        (∀ F ∈ xs, F.evalT registry.theory tv ∈ mem (dt[iv s]'hs)) →
        (∀ F ∈ ys, F.evalT registry.theory tv ∈ mem (dt[iv s]'hs)) →
        (decide (s = t) = true → ys = xs) →
        e ∈ instanceFactEquations registry.theory pats (decide (s = t)) xs ys →
        registry.theory.TermEq (e.1.eval tv) (e.2.eval tv) := by
      intro pats mem xs ys hmem hxs hys hsame' he
      simp only [instanceFactEquations, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      split_ifs at he with hone
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hone
        obtain ⟨hpx, hpy⟩ := instancePairs_mem hsame' hp
        have hFG : p.1.evalT registry.theory tv = p.2.evalT registry.theory tv :=
          onePattern_sound (fun fp => fp.evalT registry.theory (dt[iv s]'hs).valuation)
            (fun F => F.evalT registry.theory tv)
            (fun fp F hcl => registry.theory.clashFact_sound hcl _ tv) hone.2
            ((hmem _).mp (hxs _ hpx)) ((hmem _).mp (hys _ hpy))
        cases heqs : sourceFactEquations p.1 p.2 with
        | none => rw [heqs] at he; simp at he
        | some eqs =>
            rw [heqs] at he
            exact sourceFactEquations_soundT registry.theory heqs hFG e he
      · simp at he
    have he := (List.mem_filter.mp (List.mem_eraseDups.mp he)).1
    simp only [List.mem_append] at he
    rcases he with (he | he) | he
    · refine hfacts R.rule.premises GStep.premise _ _
        (fun f => by rw [GStep.mem_premise, hRule, htheory]) ?_ ?_
        (fun h => hsame h (premisesAtSlot ctx.expand)) he
      · intro F hF
        exact (premisesAtSlot_sound registry hview hF).2
      · intro F hF
        obtain ⟨ht, hmem⟩ := premisesAtSlot_sound registry hview hF
        rwa [hstep ht] at hmem
    · simp only [instanceActionEquations, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      split_ifs at he with hone
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hone
        obtain ⟨hpx, hpy⟩ :=
          instancePairs_mem (fun h => hsame h (actionsAtSlot ctx.expand)) hp
        have hlab : ∀ a, a ∈ (dt[iv s]'hs).label ↔
            ∃ ap ∈ R.rule.actions,
              ap.evalT registry.theory (dt[iv s]'hs).valuation = a := fun a => by
          rw [GStep.mem_label, hRule, htheory]
        have hx := (actionsAtSlot_sound registry hview hpx).2
        obtain ⟨ht, hy⟩ := actionsAtSlot_sound registry hview hpy
        rw [hstep ht] at hy
        have hAB : p.1.evalT registry.theory tv = p.2.evalT registry.theory tv :=
          onePattern_sound (fun ap => ap.evalT registry.theory (dt[iv s]'hs).valuation)
            (fun A => A.evalT registry.theory tv)
            (fun ap A hcl => registry.theory.clashAction_sound hcl _ tv) hone.2
            ((hlab _).mp hx) ((hlab _).mp hy)
        cases heqs : actionArgEquations p.1 p.2 with
        | none => rw [heqs] at he; simp at he
        | some eqs =>
            rw [heqs] at he
            exact actionArgEquations_soundT registry.theory heqs hAB e he
      · simp at he
    · refine hfacts R.rule.conclusions GStep.conclusion _ _
        (fun f => by rw [GStep.mem_conclusion, hRule, htheory]) ?_ ?_
        (fun h => hsame h (conclusionsAtSlot ctx.expand)) he
      · intro F hF
        exact (conclusionsAtSlot_sound registry hview hF).2
      · intro F hF
        obtain ⟨ht, hmem⟩ := conclusionsAtSlot_sound registry hview hF
        rwa [hstep ht] at hmem

/-- **`nodeEq`, extending the valuation**: two nodes at one time point are one instance
(`node_unique`), so their parameters are equal. -/
theorem nodeEq_extends {s t : TimeMetaId} (hred : checkNodeEqReduction ctx s t = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  simp only [checkNodeEqReduction] at hred
  split_ifs at hred with hst
  have hiv : iv s = iv t := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rcases hst with rfl | hst
    · rfl
    · have hcls := slotClasses_sound registry henv
      have hs := classRep_sound hcls s.val
      have ht := classRep_sound hcls t.val
      rw [hst] at hs
      exact hs.symm.trans ht
  have huniq : ∀ p ∈ nodePairs ctx s t, p.1.rule = p.2.rule ∧ ∀ x ∈ p.1.rule.rule.params,
      registry.theory.normTerm ((p.1.σ x).eval tv) =
        registry.theory.normTerm ((p.2.σ x).eval tv) := fun p hp =>
    node_unique (henv _ (mem_nodePairs hp).1) (henv _ (mem_nodePairs hp).2) hiv
  cases hps : nodePairs ctx s t with
  | nil => simp [hps] at hred
  | cons p ps =>
    simp only [hps, Option.some.injEq] at hred
    subst hred
    rw [hps] at huniq
    simp only [nodeEqBranches]
    rw [ite_eq_left (List.all_eq_true.mpr fun q hq => decide_eq_true (huniq q hq).1)]
    refine ⟨_, List.mem_singleton_self _, .append henv fun c hc => ?_⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
    have := paramEquations_sound registry.theory (huniq q hq).2 he
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      GTheory.TermEq] using this

/-- **`edgeUnique`, extending the valuation**: the provider assignment names one conclusion into
a premise, and supplies one premise out of a linear conclusion. -/
theorem edgeUnique_extends (hπ : Providers dt π) {e₁ e₂ : EdgePos}
    (hred : checkEdgeUniqueReduction ctx e₁ e₂ = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hedge : ∀ {s t : TimeMetaId} {k l : Nat}, ctx.contains (.edge s k t l) = true →
      ∃ f, iv s < iv t ∧ dt.conclusion? (iv s) k = some f ∧ dt.premise? (iv t) l = some f ∧
        π (iv t) l = some (iv s, k) := fun h => henv _ (List.contains_iff_mem.mp h)
  obtain ⟨s, k, t, l⟩ := e₁
  obtain ⟨s', k', t', l'⟩ := e₂
  simp only [checkEdgeUniqueReduction] at hred
  split_ifs at hred with hmem hpre hk hconc hl
  · simp only [Bool.and_eq_true] at hmem hpre
    obtain ⟨f, _, _, _, hπ₁⟩ := hedge hmem.1
    obtain ⟨f', _, _, _, hπ₂⟩ := hedge hmem.2
    have ht := sameSlot_sound registry henv hpre.2
    have hll : l = l' := by simpa using hpre.1
    rw [← ht, ← hll, hπ₁] at hπ₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hπ₂
    simp only [Option.some.injEq] at hred
    subst hred
    exact ⟨_, List.mem_singleton_self _, .cons henv (eqIdx_holds_of_eq hπ₂.1)⟩
  · simp only [Bool.and_eq_true] at hmem hpre
    obtain ⟨f, _, _, _, hπ₁⟩ := hedge hmem.1
    obtain ⟨f', _, _, _, hπ₂⟩ := hedge hmem.2
    have ht := sameSlot_sound registry henv hpre.2
    have hll : l = l' := by simpa using hpre.1
    rw [← ht, ← hll, hπ₁] at hπ₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hπ₂
    exact absurd (by simpa using hπ₂.2) hk
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at hmem hconc
    obtain ⟨⟨hkk, hs⟩, hlin⟩ := hconc
    have hkk : k = k' := by simpa using hkk
    have hss := sameSlot_sound registry henv hs
    obtain ⟨f, _, hc₁, hp₁, hπ₁⟩ := hedge hmem.1
    obtain ⟨f', _, hc₂, hp₂, hπ₂⟩ := hedge hmem.2
    rw [← hss, ← hkk] at hc₂ hπ₂
    have hlinf : f.isPersistent = false := by
      rcases hlin with hlin | hlin
      · exact linearConclusionAt_sound registry henv hlin hc₁
      · exact linearConclusionAt_sound registry henv hlin (by rw [← hss]; exact hc₁)
    obtain ⟨htt, _⟩ := hπ.linear_supplies_one hc₁ hlinf hp₁ hp₂ hπ₁ hπ₂
    simp only [Option.some.injEq] at hred
    subst hred
    exact ⟨_, List.mem_singleton_self _, .cons henv (eqIdx_holds_of_eq htt)⟩
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at hmem hconc
    obtain ⟨⟨hkk, hs⟩, hlin⟩ := hconc
    have hkk : k = k' := by simpa using hkk
    have hss := sameSlot_sound registry henv hs
    obtain ⟨f, _, hc₁, hp₁, hπ₁⟩ := hedge hmem.1
    obtain ⟨f', _, hc₂, hp₂, hπ₂⟩ := hedge hmem.2
    rw [← hss, ← hkk] at hc₂ hπ₂
    have hlinf : f.isPersistent = false := by
      rcases hlin with hlin | hlin
      · exact linearConclusionAt_sound registry henv hlin hc₁
      · exact linearConclusionAt_sound registry henv hlin (by rw [← hss]; exact hc₁)
    obtain ⟨_, hll⟩ := hπ.linear_supplies_one hc₁ hlinf hp₁ hp₂ hπ₁ hπ₂
    exact absurd (by simpa using hll) hl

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

/-- **`consumerCollide`, extending the valuation**: two steps consuming instances of a certified
chain top that agree below `off` are one (`chainConsumersCollide`). -/
theorem consumerCollide_extends [RegistryEvidence registry] (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {nPat : Sig.GTermPattern} {chain : List (GFactPattern Sig)}
    {off : Nat} (hred : checkConsumerCollideReduction registry ctx nPat chain off = some ctxs)
    (henv : ∀ x ∈ ctx, x.holds registry dt tv iv π) :
    ∃ ctx' ∈ ctxs, CaseExtends registry dt π ctx tv iv ctx' := by
  have hview := Ctx.expand_holds htr henv
  simp only [checkConsumerCollideReduction] at hred
  split_ifs at hred with hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  obtain ⟨⟨hwfB, hnoff⟩, hlinks⟩ := hgate
  have hlin := chainTop_isLinear registry hlinks
  generalize hsl : collideSlots (chainTop nPat chain) off ctx.expand = sl at hred
  match sl, hsl, hred with
  | [], _, hred => exact absurd hred (by simp)
  | s :: rest, hsl, hred =>
    simp only at hred
    cases hht : (rest.filter (· ≠ s)).head? with
    | none => rw [hht] at hred; exact absurd hred (by simp)
    | some t =>
      rw [hht] at hred
      simp only [Option.some.injEq] at hred
      subst hred
      have htin : t ∈ rest.filter (· ≠ s) := List.mem_of_mem_head? hht
      obtain ⟨vs, hvs, hs, hsmem⟩ := collideSlots_sound registry hview hlin
        (s := s) (by rw [hsl]; exact List.mem_cons_self)
      obtain ⟨vt, hvt, ht, htmem⟩ := collideSlots_sound registry hview hlin
        (s := t) (by rw [hsl]; exact List.mem_cons_of_mem _ (List.mem_of_mem_filter htin))
      exact ⟨_, List.mem_singleton.mpr rfl, .cons henv (eqIdx_holds_of_eq
        (chainConsumersCollide registry (RegistryEvidence.frFromFresh_sound hwfB) hnoff htr hfu
          tv chain hlinks vs vt hvs hvt hs ht hsmem htmem))⟩

end Keep

end Tamalean.Core.Refutation.Checker
