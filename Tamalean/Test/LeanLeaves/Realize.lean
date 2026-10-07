import Tamalean.Core

/-!
# Experiment: what a context says about a trace, in a form Lean's automation reads

`Constraint.holds` evaluates patterns under a valuation `tv` and normalizes at the top:
a fact is `T.normFact (F.eval tv)`, a term `T.normTerm (p.eval tv)`.  The normalizer is a
function `grind` cannot see through, so two patterns of one message look unrelated.

`realC` is the same meaning in a normal form:

* the valuation is of **normal forms** (`nv x = T.normTerm (tv x)`, `NormalVal`);
* a term (`realTerm`) is a constructor tree: at a symbol the carrier normalizes argument-wise
  (`GTheory.argwise`) the application of the symbol to the realized arguments, and only at the
  other symbols (destructors, the symbols of an AC theory) `T.normTerm` of it;
* facts and actions (`realFact`, `realAction`) are constructor applications of realized terms;
* what a constraint says about a step is a named predicate (`RuleAt`, `PremAt`, `LinPremAt`,
  `ConcAt`, `InState`, and `GDetailedTrace.actionAtIdx` for a logged action), about which the
  translation lemmas of `Lemmas.lean` are stated;
* a message quantifier ranges over normal forms.

`ctxRealized_elim` turns `CtxRealized registry dt ctx → False` into
`∀ nv iv, NormalVal nv → realC c₁ → … → realC cₙ → False` (`RealImp`) in one step, for every
context; on a literal context each `realC cₖ` unfolds, by computation alone, to a proposition
over `nv`, `iv` and the trace.  Nothing here depends on the plan or on the checker.
-/

namespace Tamalean.Test.LeanLeaves

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Terms, facts, actions -/

/-- A valuation of normal forms. -/
def NormalVal (T : GTheory Sig) (nv : Sig.TermValuation) : Prop :=
  ∀ x, T.normTerm (nv x) = nv x

/-- The valuation of the normal forms of `tv`. -/
def nvOf (T : GTheory Sig) (tv : Sig.TermValuation) : Sig.TermValuation :=
  fun x => T.normTerm (tv x)

theorem nvOf_normal (T : GTheory Sig) (tv : Sig.TermValuation) : NormalVal T (nvOf T tv) :=
  fun x => T.normTerm_idempotent (tv x)

mutual
/-- The normal form of a pattern's value under a valuation of normal forms, as a constructor
tree wherever the carrier normalizes argument-wise. -/
def realTerm (T : GTheory Sig) (nv : Sig.TermValuation) : Sig.GTermPattern → Sig.GTerm
  | .metaVar x => nv x
  | .concrete t => T.normTerm t
  | .func f args =>
      bif T.argwise f then .func f (realTerms T nv args)
      else T.normTerm (.func f (realTerms T nv args))
def realTerms (T : GTheory Sig) (nv : Sig.TermValuation) :
    List Sig.GTermPattern → List Sig.GTerm
  | [] => []
  | p :: ps => realTerm T nv p :: realTerms T nv ps
end

mutual
theorem realTerm_eq (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, realTerm T (nvOf T tv) p = T.normTerm (p.eval tv)
  | .metaVar x => rfl
  | .concrete t => rfl
  | .func f args => by
      have ih := realTerms_eq T tv args
      rw [realTerm, GTermPattern.eval_func, ih]
      cases hf : T.argwise f with
      | true =>
          rw [Bool.cond_true, T.argwise_sound f hf]
      | false =>
          rw [Bool.cond_false]
          refine T.normFunc_congr f _ _ ?_
          rw [List.map_map]
          exact List.map_congr_left fun a _ => T.normTerm_idempotent a
theorem realTerms_eq (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ ps : List Sig.GTermPattern,
      realTerms T (nvOf T tv) ps = (ps.map (·.eval tv)).map T.normTerm
  | [] => rfl
  | p :: ps => by
      rw [realTerms, realTerm_eq T tv p, realTerms_eq T tv ps]
      rfl
end

/-- A realized term is a normal form. -/
theorem realTerm_normal (T : GTheory Sig) (tv : Sig.TermValuation) (p : Sig.GTermPattern) :
    T.normTerm (realTerm T (nvOf T tv) p) = realTerm T (nvOf T tv) p := by
  rw [realTerm_eq, T.normTerm_idempotent]

def realFact (T : GTheory Sig) (nv : Sig.TermValuation) : GFactPattern Sig → GFact Sig
  | .In t => .In (realTerm T nv t)
  | .Out t => .Out (realTerm T nv t)
  | .Fr t => .Fr (realTerm T nv t)
  | .KD t => .KD (realTerm T nv t)
  | .KU t => .KU (realTerm T nv t)
  | .ProtoFact s args => .ProtoFact s (realTerms T nv args)

theorem realFact_eq (T : GTheory Sig) (tv : Sig.TermValuation) (F : GFactPattern Sig) :
    realFact T (nvOf T tv) F = F.evalT T tv := by
  cases F <;>
    simp [realFact, GFactPattern.evalT, GFactPattern.eval, T.normFact_eq, GFact.mapTerms,
      realTerm_eq, realTerms_eq]

def realAction (T : GTheory Sig) (nv : Sig.TermValuation) :
    GActionPattern Sig.toGActionSignature → GAction Sig.toGActionSignature
  | .Fresh t => .Fresh (realTerm T nv t)
  | .K t => .K (realTerm T nv t)
  | .KU t => .KU (realTerm T nv t)
  | .ProtoAction a args => .ProtoAction a (realTerms T nv args)

theorem realAction_eq (T : GTheory Sig) (tv : Sig.TermValuation)
    (A : GActionPattern Sig.toGActionSignature) :
    realAction T (nvOf T tv) A = A.evalT T tv := by
  cases A <;>
    simp [realAction, GActionPattern.evalT, GActionPattern.eval, T.normAction_eq,
      GAction.mapTerms, realTerm_eq, realTerms_eq]

/-! ## What a constraint says about a step -/

/-- The step at `i` fires the rule `r`. -/
def RuleAt (dt : GDetailedTrace Sig) (r : GLawfulProtocolRule Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, (dt[i]'h).lawfulRule = r

/-- `f` is a premise of the step at `i`. -/
def PremAt (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, f ∈ (dt[i]'h).premise

/-- `f` is a linear premise of the step at `i`: the step consumes it. -/
def LinPremAt (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, f ∈ filterLinear (dt[i]'h).premise

/-- `f` is a conclusion of the step at `i`. -/
def ConcAt (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, f ∈ (dt[i]'h).conclusion

/-- `f` is in the state before the step at `i`. -/
def InState (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (f : GFact Sig)
    (i : Nat) : Prop :=
  ∃ s, GSteps registry initialState (dt.take i) s ∧ f ∈ s

/-! ## Formulas -/

def realAtom (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) : FormulaAtom Sig → Prop
  | .action A i => dt.actionAtIdx (realAction registry.theory nv A) (iv i)
  | .tLt i j => iv i < iv j
  | .tEq i j => iv i = iv j
  | .mEq a b => realTerm registry.theory nv a = realTerm registry.theory nv b

theorem realAtom_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a : FormulaAtom Sig) :
    realAtom registry dt (nvOf registry.theory tv) iv a ↔ a.evalT registry.theory dt tv iv := by
  cases a with
  | action A i => simp only [realAtom, FormulaAtom.evalT, realAction_eq]
  | tLt i j => rfl
  | tEq i j => rfl
  | mEq a b => simp only [realAtom, FormulaAtom.evalT, realTerm_eq, GTheory.TermEq]

/-- A formula over a valuation of normal forms.  A message quantifier ranges over normal forms;
its sort is a hypothesis only when it says something. -/
def realF (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .atom true a, nv, iv => realAtom registry dt nv iv a
  | .atom false a, nv, iv => ¬ realAtom registry dt nv iv a
  | .and a b, nv, iv => realF registry dt a nv iv ∧ realF registry dt b nv iv
  | .or a b, nv, iv => realF registry dt a nv iv ∨ realF registry dt b nv iv
  | .allM .msg x body, nv, iv =>
      ∀ t, registry.theory.normTerm t = t → realF registry dt body (nv.set x t) iv
  | .allM .fresh x body, nv, iv =>
      ∀ t, registry.theory.normTerm t = t → t.IsFresh → realF registry dt body (nv.set x t) iv
  | .allM .pub x body, nv, iv =>
      ∀ t, registry.theory.normTerm t = t → t.IsConst → realF registry dt body (nv.set x t) iv
  | .exM .msg x body, nv, iv =>
      ∃ t, registry.theory.normTerm t = t ∧ realF registry dt body (nv.set x t) iv
  | .exM .fresh x body, nv, iv =>
      ∃ t, registry.theory.normTerm t = t ∧ t.IsFresh ∧ realF registry dt body (nv.set x t) iv
  | .exM .pub x body, nv, iv =>
      ∃ t, registry.theory.normTerm t = t ∧ t.IsConst ∧ realF registry dt body (nv.set x t) iv
  | .allT i body, nv, iv => ∀ k, realF registry dt body nv (iv.set i k)
  | .exT i body, nv, iv => ∃ k, realF registry dt body nv (iv.set i k)

theorem nvOf_set (T : GTheory Sig) (tv : Sig.TermValuation) (x : TermMetaId) (t : Sig.GTerm) :
    (nvOf T tv).set x (T.normTerm t) = nvOf T (tv.set x (T.normTerm t)) := by
  funext y
  simp only [TermValuation.set, nvOf]
  split
  · exact (T.normTerm_idempotent t).symm
  · rfl

theorem realF_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      realF registry dt φ (nvOf registry.theory tv) iv ↔ φ.evalT registry.theory dt tv iv := by
  intro φ
  induction φ with
  | tt => intro tv iv; simp [realF, NNFFormula.evalT]
  | ff => intro tv iv; simp [realF, NNFFormula.evalT]
  | atom pol a =>
      intro tv iv
      cases pol <;> simp only [realF, NNFFormula.evalT, realAtom_iff]
  | and a b iha ihb => intro tv iv; simp only [realF, NNFFormula.evalT, iha, ihb]
  | or a b iha ihb => intro tv iv; simp only [realF, NNFFormula.evalT, iha, ihb]
  | allT i body ih => intro tv iv; simp only [realF, NNFFormula.evalT, ih]
  | exT i body ih => intro tv iv; simp only [realF, NNFFormula.evalT, ih]
  | allM s x body ih =>
      intro tv iv
      have key : ∀ t, realF registry dt body ((nvOf registry.theory tv).set x
            (registry.theory.normTerm t)) iv ↔
          body.evalT registry.theory dt (tv.set x (registry.theory.normTerm t)) iv := by
        intro t; rw [nvOf_set]; exact ih _ _
      cases s <;> simp only [realF, NNFFormula.evalT, VarSort.ok]
      · constructor
        · intro h t _
          exact (key t).mp (h _ (registry.theory.normTerm_idempotent t))
        · intro h t ht
          have := (key t).mpr (h t trivial)
          rwa [ht] at this
      · constructor
        · intro h t hok
          exact (key t).mp (h _ (registry.theory.normTerm_idempotent t) hok)
        · intro h t ht hok
          have := (key t).mpr (h t (by rwa [ht]))
          rwa [ht] at this
      · constructor
        · intro h t hok
          exact (key t).mp (h _ (registry.theory.normTerm_idempotent t) hok)
        · intro h t ht hok
          have := (key t).mpr (h t (by rwa [ht]))
          rwa [ht] at this
  | exM s x body ih =>
      intro tv iv
      have key : ∀ t, realF registry dt body ((nvOf registry.theory tv).set x
            (registry.theory.normTerm t)) iv ↔
          body.evalT registry.theory dt (tv.set x (registry.theory.normTerm t)) iv := by
        intro t; rw [nvOf_set]; exact ih _ _
      cases s <;> simp only [realF, NNFFormula.evalT, VarSort.ok]
      · constructor
        · rintro ⟨t, ht, h⟩
          exact ⟨t, trivial, (key t).mp (by rwa [ht])⟩
        · rintro ⟨t, _, h⟩
          exact ⟨_, registry.theory.normTerm_idempotent t, (key t).mpr h⟩
      · constructor
        · rintro ⟨t, ht, hok, h⟩
          exact ⟨t, by rwa [ht], (key t).mp (by rwa [ht])⟩
        · rintro ⟨t, hok, h⟩
          exact ⟨_, registry.theory.normTerm_idempotent t, hok, (key t).mpr h⟩
      · constructor
        · rintro ⟨t, ht, hok, h⟩
          exact ⟨t, by rwa [ht], (key t).mp (by rwa [ht])⟩
        · rintro ⟨t, hok, h⟩
          exact ⟨_, registry.theory.normTerm_idempotent t, hok, (key t).mpr h⟩

/-! ## Constraints and contexts -/

/-- What a constraint says about the trace, over a valuation of normal forms. -/
def realC (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) : Constraint Sig → Prop
  | .formula φ => realF registry dt φ nv iv
  | .frPremise n slot => LinPremAt dt (.Fr (realTerm registry.theory nv n)) (iv slot)
  | .factInState F slot => InState registry dt (realFact registry.theory nv F) (iv slot)
  | .premiseAt F slot => PremAt dt (realFact registry.theory nv F) (iv slot)
  | .termCondition (.isFresh p) => (realTerm registry.theory nv p).IsFresh
  | .termCondition (.isConst p) => (realTerm registry.theory nv p).IsConst
  | .ruleAt rule slot => RuleAt dt rule (iv slot)
  | .conclusionAt F slot => ConcAt dt (realFact registry.theory nv F) (iv slot)

theorem realC_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (c : Constraint Sig) :
    realC registry dt (nvOf registry.theory tv) iv c ↔ c.holds registry dt tv iv := by
  cases c with
  | formula φ => exact realF_iff registry dt φ tv iv
  | frPremise n slot =>
      simp only [realC, Constraint.holds, LinPremAt]
      rw [show GFact.Fr (realTerm registry.theory (nvOf registry.theory tv) n)
        = realFact registry.theory (nvOf registry.theory tv) (.Fr n) from rfl, realFact_eq]
  | factInState F slot => simp only [realC, Constraint.holds, InState, realFact_eq]
  | premiseAt F slot => simp only [realC, Constraint.holds, PremAt, realFact_eq]
  | termCondition c =>
      cases c <;> simp only [realC, Constraint.holds, GTermCondition.evalT, realTerm_eq]
  | ruleAt rule slot => rfl
  | conclusionAt F slot => simp only [realC, Constraint.holds, ConcAt, realFact_eq]

/-- `realC c₁ → … → realC cₙ → goal`. -/
def RealImp (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) (goal : Prop) : Ctx Sig → Prop
  | [] => goal
  | c :: cs => realC registry dt nv iv c → RealImp registry dt nv iv goal cs

theorem RealImp.elim {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {nv : Sig.TermValuation} {iv : TimeValuation} {goal : Prop} :
    ∀ {ctx : Ctx Sig}, RealImp registry dt nv iv goal ctx →
      (∀ c ∈ ctx, realC registry dt nv iv c) → goal
  | [], h, _ => h
  | c :: _, h, hall =>
      RealImp.elim (h (hall c (List.mem_cons_self ..)))
        fun d hd => hall d (List.mem_cons_of_mem _ hd)

/-- **Realization in one step.**  A realized context is contradictory as soon as its
constraints, read over a valuation of normal forms, are. -/
theorem ctxRealized_elim {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig}
    (h : ∀ (nv : Sig.TermValuation) (iv : TimeValuation),
      (∀ x, registry.theory.normTerm (nv x) = nv x) → RealImp registry dt nv iv False ctx) :
    CtxRealized registry dt ctx → False := by
  rintro ⟨tv, iv, henv⟩
  exact (h (nvOf registry.theory tv) iv (nvOf_normal _ tv)).elim
    fun c hc => (realC_iff registry dt tv iv c).mpr (henv c hc)

end Tamalean.Test.LeanLeaves
