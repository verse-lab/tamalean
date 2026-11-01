module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Core.Proof.Constraints.ExpandSound
public import Tamalean.Core.Normalized.ConstructorLaws
public import Tamalean.Core.Theory.TheorySound
import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# The syntactic closer: the proofs

The soundness of the syntactic closer (`checkCloserF`): a context it judges closed has no
realization, when each of its two flags supplies the law it stands for (`fs`, that no application
normalizes to a fresh name; `cs`, that no application of a declared constructor does).  It holds
at the registry's own flags, the instance the search runs (`checkCloserF_contra_sound`), and on a
context's source view, the expansion followed by the nodes, which is what the search gives it
(`checkCloserF_sourceView_sound`).  The code it is about is in `RefutationChecker.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {registry : GRuleRegistry Sig}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## An observed action against a universal negative one -/

/-- A successful `allMActionMatches` supplies the ground message with which to
instantiate the universal formula. -/
private theorem allMActionMatches_sound (x : TermMetaId)
    (Aneg A : GActionPattern Sig) (h : allMActionMatches x Aneg A = true)
    (tv : Sig.TermValuation) :
    ∃ t, Aneg.eval (tv.set x t) = A.eval tv := by
  simp only [allMActionMatches, Bool.and_eq_true] at h
  obtain ⟨hmetas, hsome⟩ := h
  cases hm : matchActionPat Aneg A [] with
  | none => simp [hm] at hsome
  | some σ =>
      refine ⟨(σ.toSubst x).eval tv, ?_⟩
      have hpat : Aneg.subst σ.toSubst = A :=
        GActionPattern.matchActionPat_sound hm
      calc
        Aneg.eval (tv.set x ((σ.toSubst x).eval tv)) =
            Aneg.eval (fun id => (σ.toSubst id).eval tv) := by
          apply GActionPattern.eval_congr
          intro id hid
          have hidEq : id = x :=
            of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
          subst id
          simp [TermValuation.set]
        _ = (Aneg.subst σ.toSubst).eval tv :=
          (GActionPattern.eval_subst σ.toSubst Aneg tv).symm
        _ = A.eval tv := by rw [hpat]

/-- Theory-aware form of `allMActionMatches_sound`: formula quantifiers bind a
normal form, which denotes the same normalized action as the raw matcher
witness. -/
private theorem allMActionMatches_soundT (T : GTheory Sig) (x : TermMetaId)
    (Aneg A : GActionPattern Sig) (h : allMActionMatches x Aneg A = true)
    (tv : Sig.TermValuation) :
    ∃ t, Aneg.evalT T (tv.set x (T.normTerm t)) = A.evalT T tv := by
  have hparts := h
  simp only [allMActionMatches, Bool.and_eq_true] at hparts
  have hmetas : Aneg.metas.all (fun id => decide (id = x)) = true := hparts.1
  obtain ⟨t, heval⟩ := allMActionMatches_sound x Aneg A h tv
  refine ⟨t, ?_⟩
  calc
    Aneg.evalT T (tv.set x (T.normTerm t)) =
        Aneg.evalT T (tv.set x t) := by
      apply GActionPattern.evalT_congr_normal T Aneg
      intro id hid
      have hidEq : id = x :=
        of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
      subst id
      simp only [TermValuation.set]
      split
      · exact T.normTerm_idempotent t
      · contradiction
    _ = A.evalT T tv := congrArg T.normAction heval

/-- Soundness of the two universal-negative action shapes `checkUniversalNegativeAction`
recognizes. -/
private theorem checkUniversalNegativeAction_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (A : GActionPattern Sig) (slot : TimeMetaId) (d : Constraint Sig)
    (hobs : dt.actionAtIdx (A.evalT registry.theory tv) (iv slot))
    (hd : d.holds registry dt tv iv π)
    (hchk : checkUniversalNegativeAction A d = true) : False := by
  unfold checkUniversalNegativeAction at hchk
  split at hchk
  · rename_i bound Aneg bodySlot
    simp only [decide_eq_true_eq] at hchk
    obtain ⟨rfl, rfl⟩ := hchk
    have hno : ∀ k, ¬ dt.actionAtIdx (Aneg.evalT registry.theory tv) k := by
      simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
        TimeValuation.set] using hd
    exact hno _ hobs
  · rename_i x bound Aneg bodySlot
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨rfl, hmatch⟩ := hchk
    obtain ⟨t, heval⟩ := allMActionMatches_soundT registry.theory x Aneg A hmatch tv
    have hno := hd t (by trivial) (iv slot)
    have hno' : ¬ dt.actionAtIdx
        (Aneg.evalT registry.theory (tv.set x (registry.theory.normTerm t))) (iv slot) := by
      simpa [NNFFormula.evalT, FormulaAtom.evalT, TimeValuation.set] using hno
    apply hno'
    rw [heval]
    exact hobs
  · simp at hchk

/-! ## A fresh name against an application -/

private theorem isFunctionPattern_norm_not_fresh (T : GTheory Sig) (hfs : T.FreshSafe)
    (t : Sig.GTermPattern) (tv : Sig.TermValuation)
    (h : isFunctionPattern t = true) :
    ¬ (T.normTerm (t.eval tv)).IsFresh := by
  cases t with
  | func f args =>
      simpa [GTermPattern.eval] using
        T.normFunc_not_fresh hfs f (args.map (GTermPattern.eval · tv))
  | metaVar _ | fresh _ | const _ => simp [isFunctionPattern] at h

private theorem isConstructorFunctionPattern_norm_not_fresh (T : GTheory Sig)
    (hcs : T.ConstructorStructural) (t : Sig.GTermPattern) (tv : Sig.TermValuation)
    (h : isConstructorFunctionPattern t = true) :
    ¬ (T.normTerm (t.eval tv)).IsFresh := by
  cases t with
  | func f args =>
      have hf : Sig.isDestructor f = false := by
        simpa [isConstructorFunctionPattern] using h
      rw [GTermPattern.eval_func, hcs.argwise f hf]
      simp [GTerm.IsFresh]
  | metaVar _ | fresh _ | const _ => simp [isConstructorFunctionPattern] at h

/-- A pattern `freshClashPattern` accepts never normalizes to a fresh name, when each flag
supplies its law. -/
theorem freshClashPattern_norm_not_fresh (T : GTheory Sig) {fs cs : Bool}
    (hfs : fs = true → T.FreshSafe) (hcs : cs = true → T.ConstructorStructural)
    (t : Sig.GTermPattern) (tv : Sig.TermValuation)
    (h : freshClashPattern fs cs t = true) :
    ¬ (T.normTerm (t.eval tv)).IsFresh := by
  rw [freshClashPattern, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true] at h
  obtain ⟨hgate, hfun⟩ := h
  rcases hgate with hf | ⟨hc, hhead⟩
  · exact isFunctionPattern_norm_not_fresh T (hfs hf) t tv hfun
  · exact isConstructorFunctionPattern_norm_not_fresh T (hcs hc) t tv hhead

private theorem checkFreshFunctionEqualityF_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    {fs cs : Bool} (fresh : Sig.GTermPattern) (d : Constraint Sig)
    (hfs : fs = true → registry.theory.FreshSafe)
    (hcs : cs = true → registry.theory.ConstructorStructural)
    (hfresh : (GTermCondition.isFresh fresh).evalT registry.theory tv)
    (hd : d.holds registry dt tv iv π)
    (hchk : checkFreshFunctionEqualityF fs cs fresh d = true) : False := by
  unfold checkFreshFunctionEqualityF at hchk
  split at hchk
  · rename_i lhs rhs
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hd
    simp only [GTermCondition.evalT] at hfresh
    rcases hchk with ⟨rfl, hrhs⟩ | ⟨rfl, hlhs⟩
    · exact freshClashPattern_norm_not_fresh registry.theory hfs hcs rhs tv hrhs (hd ▸ hfresh)
    · exact freshClashPattern_norm_not_fresh registry.theory hfs hcs lhs tv hlhs
        (hd.symm ▸ hfresh)
  · simp at hchk

/-! ## An or-shaped universal escape met by two observations -/

/-- A successful `witnessOf` supplies the ground message with which the
universal instantiates to the observed action. -/
private theorem witnessOf_sound (x : TermMetaId) (Aneg A : GActionPattern Sig)
    {w : Sig.GTermPattern} (h : witnessOf x Aneg A = some w)
    (tv : Sig.TermValuation) :
    Aneg.eval (tv.set x (w.eval tv)) = A.eval tv := by
  simp only [witnessOf] at h
  by_cases hmetas : Aneg.metas.all (fun id => decide (id = x)) = true
  · rw [ite_eq_left hmetas] at h
    cases hm : matchActionPat Aneg A [] with
    | none => rw [hm] at h; simp at h
    | some σ =>
        rw [hm] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have hpat : Aneg.subst σ.toSubst = A :=
          GActionPattern.matchActionPat_sound hm
        calc
          Aneg.eval (tv.set x ((σ.toSubst x).eval tv)) =
              Aneg.eval (fun id => (σ.toSubst id).eval tv) := by
            apply GActionPattern.eval_congr
            intro id hid
            have hidEq : id = x :=
              of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
            subst id
            simp [TermValuation.set]
          _ = (Aneg.subst σ.toSubst).eval tv :=
            (GActionPattern.eval_subst σ.toSubst Aneg tv).symm
          _ = A.eval tv := by rw [hpat]
  · rw [ite_eq_right hmetas] at h; simp at h

/-- Formula quantifiers normalize a successful syntactic witness before
binding it; this does not change the action's normalized evaluation. -/
private theorem witnessOf_soundT (T : GTheory Sig) (x : TermMetaId)
    (Aneg A : GActionPattern Sig) {w : Sig.GTermPattern}
    (h : witnessOf x Aneg A = some w) (tv : Sig.TermValuation) :
    Aneg.evalT T (tv.set x (T.normTerm (w.eval tv))) = A.evalT T tv := by
  have hmetas : Aneg.metas.all (fun id => decide (id = x)) = true := by
    simp only [witnessOf] at h
    by_cases hall : Aneg.metas.all (fun id => decide (id = x)) = true
    · exact hall
    · rw [ite_eq_right hall] at h
      simp at h
  have heval := witnessOf_sound x Aneg A h tv
  calc
    Aneg.evalT T (tv.set x (T.normTerm (w.eval tv))) =
        Aneg.evalT T (tv.set x (w.eval tv)) := by
      apply GActionPattern.evalT_congr_normal T Aneg
      intro id hid
      have hidEq : id = x :=
        of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
      subst id
      simp only [TermValuation.set]
      split
      · exact T.normTerm_idempotent (w.eval tv)
      · contradiction
    _ = A.evalT T tv := congrArg T.normAction heval

/-- Soundness of the or-shaped universal-negative closer: instantiate the
universal at the shared witness and the observed slot; each disjunct then
contradicts one positive observation. -/
private theorem checkUniversalNegativeOrEscape_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (ctx : Ctx Sig) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (d : Constraint Sig) (hdmem : d ∈ ctx)
    (hchk : checkUniversalNegativeOrEscape ctx d = true) : False := by
  unfold checkUniversalNegativeOrEscape at hchk
  split at hchk
  · rename_i x bound Aneg₁ slot₁ Aneg₂ slot₂
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hchk
    obtain ⟨⟨rfl, hslot₂⟩, c₁, hc₁mem, hc₁⟩ := hchk
    split at hc₁
    · rename_i A₁ s₁
      split at hc₁
      · simp at hc₁
      · rename_i w hw₁
        rw [List.any_eq_true] at hc₁
        obtain ⟨c₂, hc₂mem, hc₂⟩ := hc₁
        split at hc₂
        · rename_i A₂ s₂
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc₂
          obtain ⟨rfl, hw₂⟩ := hc₂
          have hobs₁ : dt.actionAtIdx (A₁.evalT registry.theory tv) (iv s₁) :=
            henv _ hc₁mem
          have hobs₂ : dt.actionAtIdx (A₂.evalT registry.theory tv) (iv s₂) :=
            henv _ hc₂mem
          have hW₁ := witnessOf_soundT registry.theory x Aneg₁ A₁ hw₁ tv
          have hW₂ := witnessOf_soundT registry.theory x Aneg₂ A₂ hw₂ tv
          have hinst := henv _ hdmem (w.eval tv) (by trivial) (iv s₁)
          rcases hinst with hno | hno
          · apply hno
            simp only [FormulaAtom.evalT]
            have hb : TimeValuation.set iv slot₁ (iv s₁) slot₁ = iv s₁ := by
              simp [TimeValuation.set]
            rw [hb, hW₁]
            exact hobs₁
          · apply hno
            simp only [FormulaAtom.evalT]
            have hb : TimeValuation.set iv slot₁ (iv s₁) s₂ = iv s₂ := by
              simp [TimeValuation.set, hslot₂]
            rw [hb, hW₂]
            exact hobs₂
        · simp at hc₂
    · simp at hc₁
  · simp at hchk

/-! ## Two nodes of different rules at one time point -/

/-- Two nodes the context realizes at one time point have one rule. -/
private theorem node_rule_eq (dt : GDetailedTrace Sig) {tv : Sig.TermValuation}
    {iv : TimeValuation} {s t : TimeMetaId} {n m : Node Sig}
    (hn : (Constraint.node s n).holds registry dt tv iv π)
    (hm : (Constraint.node t m).holds registry dt tv iv π) (hst : iv s = iv t) :
    n.rule = m.rule := by
  obtain ⟨hs, hsr, -⟩ := hn
  obtain ⟨ht, htr, -⟩ := hm
  have : (dt[iv s]'hs).lawfulRule = (dt[iv t]'ht).lawfulRule := by
    simp only [hst]
  rw [← hsr, ← htr, this]

private theorem checkRuleMismatchAtEqualSlots_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (ctx : Ctx Sig) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    (hchk : checkRuleMismatchAtEqualSlots ctx = true) : False := by
  rw [checkRuleMismatchAtEqualSlots, List.any_eq_true] at hchk
  obtain ⟨c, hcmem, hc⟩ := hchk
  split at hc
  · rename_i left right
    rw [List.any_eq_true] at hc
    obtain ⟨d, hdmem, hd⟩ := hc
    split at hd
    · rename_i ruleSlot n
      rw [List.any_eq_true] at hd
      obtain ⟨e, hemem, he⟩ := hd
      split at he
      · rename_i otherSlot m
        simp only [decide_eq_true_eq] at he
        obtain ⟨halign, hne⟩ := he
        have htime : iv left = iv right := by
          simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hcmem
        apply hne
        rcases halign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (node_rule_eq dt (henv _ hdmem) (henv _ hemem) htime).symm
        · exact (node_rule_eq dt (henv _ hdmem) (henv _ hemem) htime.symm).symm
      · simp at he
    · simp at hd
  · simp at hc

/-! ## The closer -/

/-- At `fs = true` the gated closer is the ungated one, for every `cs`. -/
theorem checkCloserF_true (ctx : Ctx Sig) (c : Closer) :
    checkCloserF true ctx c = checkCloser ctx c := by
  cases c; rfl

/-- **The syntactic closer is sound**: a context it judges closed has no realization, when each
flag supplies its law. -/
theorem checkCloserF_contra_sound' (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig) (fs cs : Bool)
    (hfs : fs = true → registry.theory.FreshSafe)
    (hcs : cs = true → registry.theory.ConstructorStructural)
    (hchk : checkCloserF fs ctx .contra cs = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [checkCloserF, Bool.or_eq_true] at hchk
  rcases hchk with (((((hcomp | hforall) | hrules) | hfreshFunction) |
    hequalSlotRules) | horEscape) | hfreshPattern
  · -- complementary atoms
    rw [List.any_eq_true] at hcomp
    obtain ⟨c, hcmem, hc⟩ := hcomp
    split at hc
    · simp only [List.contains_eq_mem, decide_eq_true_eq] at hc
      exact henv _ hcmem (henv _ hc)
    · simp at hc
  · -- an observed action against a universal negative one
    rw [List.any_eq_true] at hforall
    obtain ⟨d, hdmem, hd⟩ := hforall
    rw [Bool.and_eq_true, List.any_eq_true] at hd
    obtain ⟨-, c, hcmem, hc⟩ := hd
    split at hc
    · rename_i A slot
      exact checkUniversalNegativeAction_sound dt tv iv A slot d
        (henv _ hcmem) (henv _ hdmem) hc
    · simp at hc
  · -- two nodes of different rules at one slot
    rw [List.any_eq_true] at hrules
    obtain ⟨c, hcmem, hc⟩ := hrules
    split at hc
    · rename_i slot n
      rw [List.any_eq_true] at hc
      obtain ⟨d, hdmem, hd⟩ := hc
      split at hd
      · rename_i otherSlot m
        simp only [decide_eq_true_eq] at hd
        obtain ⟨rfl, hne⟩ := hd
        exact hne (node_rule_eq dt (henv _ hdmem) (henv _ hcmem) rfl)
      · simp at hd
    · simp at hc
  · -- a fresh name equated with an application
    rw [List.any_eq_true] at hfreshFunction
    obtain ⟨c, hcmem, hc⟩ := hfreshFunction
    split at hc
    · rename_i fresh
      rw [List.any_eq_true] at hc
      obtain ⟨d, hdmem, hd⟩ := hc
      exact checkFreshFunctionEqualityF_sound dt tv iv fresh d hfs hcs
        (henv _ hcmem) (henv _ hdmem) hd
    · simp at hc
  · exact checkRuleMismatchAtEqualSlots_sound dt tv iv ctx henv hequalSlotRules
  · rw [List.any_eq_true] at horEscape
    obtain ⟨d, hdmem, hd⟩ := horEscape
    exact checkUniversalNegativeOrEscape_sound dt tv iv ctx henv d hdmem hd
  · -- a fresh name that is an application
    rw [List.any_eq_true] at hfreshPattern
    obtain ⟨c, hcmem, hc⟩ := hfreshPattern
    split at hc
    · rename_i fresh
      have hfresh := henv _ hcmem
      simp only [Constraint.holds, GTermCondition.evalT] at hfresh
      exact freshClashPattern_norm_not_fresh registry.theory hfs hcs fresh tv hc hfresh
    · simp at hc

/-- **The gated closer is sound at the registry's own flags**, the instance the search runs. -/
theorem checkCloserF_contra_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig)
    (hchk : checkCloserF registry.theory.freshSafe ctx .contra
      registry.theory.constructorStructural = true)
    (hreal : CtxRealized registry dt ctx) : False :=
  checkCloserF_contra_sound' registry ctx _ _ registry.theory.freshSafe_of_flag
    registry.theory.constructorStructural_spec hchk hreal

/-- **…and on a context's source view**, its expansion followed by its nodes, which is what the
search gives it (`leafCloses`): a realized context realizes its source view. -/
theorem checkCloserF_sourceView_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig)
    (hchk : checkCloserF registry.theory.freshSafe ctx.sourceView .contra
      registry.theory.constructorStructural = true)
    (hreal : CtxRealized registry dt ctx) : False :=
  let ⟨tv, iv, π, hπ, henv⟩ := hreal
  checkCloserF_contra_sound registry ctx.sourceView hchk
    ⟨tv, iv, π, hπ, Ctx.sourceView_holds henv⟩

/-- **The ungated closer is sound under a carrier with the freshness law.**  Without it, it is
not: an application may normalize to a fresh name. -/
theorem checkCloser_contra_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (ctx : Ctx Sig)
    (hfs : registry.theory.FreshSafe)
    (hchk : checkCloser ctx .contra = true)
    (hreal : CtxRealized registry dt ctx) : False :=
  checkCloserF_contra_sound' registry ctx true false (fun _ => hfs) (by simp)
    (by rw [checkCloserF_true]; exact hchk) hreal

end Tamalean.Core.Refutation.Checker
