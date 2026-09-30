import TamaleanCore.Normalized.Origination
import TamaleanCore.Proof.Constraints.Constraint
import TamaleanCore.Proof.Invariants.KnowledgeInvariant

/-!
# Attacker knowledge between facts and actions

Three reductions connect the attacker's facts to the actions lemmas are stated on, each gated by a
property of the registry decided once:

* `kuLog`: every rule that concludes `KU p` also logs the action `KU p` (the attacker's
  `coerce`, `pub`, `gen_fresh` and construction rules do; protocol rules conclude no `KU`;
  `kuLoggedB`).  So a `KU t` fact reachable at `#s` was logged as the action `KU t` at some step
  before `#s` (Tamarin's rule turning a `KU` premise into a `KU` action), and a lemma whose guard
  mentions `KU` matches against it.
* `kuFact`: conversely, every rule logging `KU p` concludes `KU p` (`kuConcludedB`), so a logged
  `KU t` at `#j` is a reachable fact at the slot right after `#j`, with no step between them,
  whose sources the search then solves, as Tamarin solves a `KU` action by the rule instance at
  `#j`: whatever produced it happened at or before `#j`.
* `inLog`: every rule concluding `In p` is the attacker's send, which logs `K p` and has the
  premise `KU p` (`inFromSendB`), so a reachable `In t` was sent at a step before, with `K t` and
  a reachable `KU t` there.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore TamaleanCore.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-- Every rule concluding `KU p` logs the action `KU p`. -/
def kuLoggedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .KU p => decide (GActionPattern.KU p ∈ lr.rule.actions)
    | _ => true

/-- **The `kuLog t s` reduction**: the context's reachable `KU t` at `#s` was logged as the
action `KU t` at a fresh slot before `#s`. -/
def checkKuLogReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (s : TimeMetaId) : Option (List (Ctx Sig)) :=
  if kuLoggedB registry && ctx.contains (.factInState (.KU t) s) then
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [[Constraint.observed (.KU t) p, Constraint.ltIdx p s] ++ ctx]
  else none

theorem checkKuLogReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId) (ctxs : List (Ctx Sig))
    (hred : checkKuLogReduction registry ctx t s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkKuLogReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨st, hpre, hKU⟩ := henv _ hmem
  obtain ⟨j, hj, hjs, hconcl, hrule, -⟩ := fact_origin hpre hKU
  -- the producing rule's conclusion pattern is some `KU q`, which it also logs
  obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp hconcl
  cases fp with
  | KU q =>
      have hlog : GActionPattern.KU q ∈ (dt[j]'hj).lawfulRule.rule.actions := by
        have h1 := (List.all_eq_true.mp hB) _ hrule
        have h2 := (List.all_eq_true.mp h1) _ hfp
        simpa using h2
      simp only [evalT_KU, GFact.KU.injEq] at hev
      have hlab : GAction.KU (registry.theory.normTerm (t.eval tv)) ∈ (dt[j]'hj).label :=
        GStep.mem_label.mpr ⟨_, hlog, by simp [hev]⟩
      set p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
      refine ⟨_, List.mem_singleton_self _, tv, TimeValuation.set iv p j, ?_⟩
      have hfresh : ∀ c ∈ ctx, ∀ u ∈ c.timeMetas, u ≠ p := by
        intro c hc u hu hup
        have := slot_lt_ctxSlotCeil hc hu
        rw [hup] at this
        exact Nat.lt_irrefl _ this
      have hsp : s ≠ p := hfresh _ hmem s (by simp [Constraint.timeMetas])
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

/-- Every rule logging the action `KU p` concludes `KU p`. -/
def kuConcludedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap =>
    match ap with
    | .KU p => decide (GFactPattern.KU p ∈ lr.rule.conclusions)
    | _ => true

/-- No step lies strictly between `s` and `t`: `∀#k. ¬(#s < #k) ∨ ¬(#k < #t)`, the bound `k`
distinct from both.  The ordering reasoning (`before`, `adjEdges`) reads it off as `#x ≤ #s` for
every `#x < #t` of the context, and `#t ≤ #y` for every `#s < #y`. -/
def Constraint.adjacent (s t k : TimeMetaId) : Constraint Sig :=
  .formula (.allT k (.or (.atom false (.tLt s k)) (.atom false (.tLt k t))))

/-- **The `kuFact t j` reduction**: the context's logged `KU t` at `#j` is reachable at a fresh
slot `#p` right after `#j`: `#j < #p`, and no step lies strictly between them
(`Constraint.adjacent`), since `#p` is `#j + 1`.  The sources of the reachable `KU t` (the
exposure analysis, say) then take over: they place its producing step before `#p`, hence at or
before `#j`, and everything that step needs strictly before `#j`.  Tamarin solves a `KU t`
action at `#j` by the attacker's rule instance at `#j` itself (`solveAction`, CR-rule `S_at`,
in `Theory/Constraint/Solver/Goals.hs`), whose premises lie before `#j` (`DG2_{2,u}`, in
`Reduction.hs`).  Here the producing step lies at or before `#j`, which gives the ordering
reasoning (`before`) the same consequences for everything that step needs. -/
def checkKuFactReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (j : TimeMetaId) : Option (List (Ctx Sig)) :=
  if kuConcludedB registry && ctx.contains (Constraint.observed (.KU t) j) then
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [[Constraint.factInState (.KU t) p, Constraint.ltIdx j p,
      Constraint.adjacent j p ⟨ctxSlotCeil ctx + 1⟩] ++ ctx]
  else none

theorem checkKuFactReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId)
    (ctxs : List (Ctx Sig)) (hred : checkKuFactReduction registry ctx t j = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkKuFactReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  have hobs := henv _ hmem
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU] at hobs
  obtain ⟨hj, hlab⟩ := hobs
  obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp hlab
  cases ap with
  | KU q =>
      have hcon : GFactPattern.KU q ∈ (dt[iv j]'hj).lawfulRule.rule.conclusions := by
        have hrule := registry.rule_mem_of_traces htr hj
        have h1 := (List.all_eq_true.mp hB) _ hrule
        have h2 := (List.all_eq_true.mp h1) _ hap
        simpa using h2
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
      have hjp : j ≠ p := hfresh _ hmem j (by simp [Constraint.observed, Constraint.timeMetas,
        NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      have hjk : j ≠ ⟨ctxSlotCeil ctx + 1⟩ := by
        intro h
        have := slot_lt_ctxSlotCeil hmem (s := j) (by simp [Constraint.observed,
          Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
          TraceFormula.timeMetas])
        rw [h] at this
        exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt this)
      have hpk : p ≠ ⟨ctxSlotCeil ctx + 1⟩ := by
        simp [p]
      refine ⟨_, List.mem_singleton_self _, tv, TimeValuation.set iv p (iv j + 1), ?_⟩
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

/-- Every rule concluding `In p` logs `K p` and has the premise `KU p` (the attacker's
`isend`, `[KU x] --[K x]-> [In x]`; protocol rules conclude no `In`). -/
def inFromSendB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .In p => decide (GActionPattern.K p ∈ lr.rule.actions) &&
        decide (GFactPattern.KU p ∈ lr.rule.premises)
    | _ => true

/-- **The `inLog t s` reduction**: the context's reachable `In t` at `#s` was sent at a fresh
slot `#p` before `#s`, which logged `K t` and had `KU t` available.  Tamarin inserts this
`isend` node as soon as an `In` premise appears. -/
def checkInLogReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (s : TimeMetaId) : Option (List (Ctx Sig)) :=
  if inFromSendB registry && ctx.contains (.factInState (.In t) s) then
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [[Constraint.observed (.K t) p, Constraint.factInState (.KU t) p,
      Constraint.ltIdx p s] ++ ctx]
  else none

theorem checkInLogReduction_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (ctx : Ctx Sig) (t : Sig.GTermPattern) (s : TimeMetaId)
    (ctxs : List (Ctx Sig)) (hred : checkInLogReduction registry ctx t s = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [checkInLogReduction] at hred
  split_ifs at hred with hg
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hg
  obtain ⟨hB, hmem⟩ := hg
  simp only [Option.some.injEq] at hred
  subst hred
  obtain ⟨st, hpre, hIn⟩ := henv _ hmem
  obtain ⟨j, hj, hjs, hconcl, hrule, -⟩ := fact_origin hpre hIn
  obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp hconcl
  cases fp with
  | In q =>
      have hgate := (List.all_eq_true.mp ((List.all_eq_true.mp hB) _ hrule)) _ hfp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
      obtain ⟨hK, hKU⟩ := hgate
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
      have hsp : s ≠ p := hfresh _ hmem s (by simp [Constraint.timeMetas])
      refine ⟨_, List.mem_singleton_self _, tv, TimeValuation.set iv p j, ?_⟩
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

end TamaleanCore.Refutation.Checker
