import Tamalean.Core.Proof.Sources.SourceSetsSound
import Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Engine.Syntax.Attacker

/-!
# Message-deduction rule-outs (no sources lemmas)

Covering `KU(s)` for a *fresh* secret `s` faces the generic attacker rules `pub`
and `gen_fresh` as sources.  Tamarin rules them out via sorts + freshness, with no
sources lemma; we do the same, generically:

* **`pub`** carries the side condition `isConst x`, so a `pub` step concluding
  `KU(s)` forces `IsConst s` — impossible for a fresh `s` (`pub_concludes_const`).
* **`gen_fresh`** consumes `Fr s`, which is linear and consumed once — so it cannot
  also be consumed by the protocol step that produced `s` (handled via
  `fresh_consumed_unique`, in the assembly).

Neither needs a `TermSourceRefinement`; both are protocol-independent facts about
the fixed attacker rules.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- A `pub` step that concludes `KU s` forces `s` to be a **constant** — its side
condition is `isConst x` and its sole conclusion is `KU x`.  Hence `pub` can never
produce `KU(s)` for a fresh `s` (combine with `IsFresh.not_const`). -/
theorem AttackerRules.pub_concludes_const {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) (hpub : (dt[p]'hp).lawfulRule = AttackerRules.pub Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hside : (dt[p]'hp).sideConditionsHold) :
    s.IsConst := by
  have hs : s = (dt[p]'hp).theory.normTerm
      (AttackerRules.x.eval (dt[p]'hp).valuation) := by
    rw [GStep.conclusion, hpub] at hconcl
    simp only [AttackerRules.pub, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
      GFact.mapTerms, GFactPattern.eval] at hconcl
    exact (GFact.KU.injEq .. ▸ hconcl)
  have := hside
  rw [GStep.sideConditionsHold, hpub] at this
  have hsc := this (.isConst AttackerRules.x) (by simp [AttackerRules.pub])
  rw [hs]
  simpa [GTermCondition.evalT] using hsc

/-- **`pub` rule-out.**  A `pub` step cannot produce `KU(s)` for a **fresh** `s`:
it would force `IsConst s`, contradicting `IsFresh s`.  Directly `False` — the
covering branch is discharged by supplying `s`'s freshness. -/
theorem AttackerRules.pub_not_producer {dt : GDetailedTrace Sig} {p : Nat} (hp : p < dt.length)
    (hpub : (dt[p]'hp).lawfulRule = AttackerRules.pub Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hside : (dt[p]'hp).sideConditionsHold)
    (hfresh : s.IsFresh) : False :=
  hfresh.not_const (AttackerRules.pub_concludes_const hp hpub hconcl hside)

/-- A `gen_fresh` step that concludes `KU s` **consumes** `Fr s` (its premise is
`Fr x`, its conclusion `KU x`).  Since `Fr s` is linear and consumed once, it
cannot also be the `Fr s` the protocol consumed to make `s` — the contradiction
that rules `gen_fresh` out, drawn (in the assembly) via `fresh_consumed_unique`. -/
theorem AttackerRules.genFresh_consumes_fresh {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) (hgf : (dt[p]'hp).lawfulRule = AttackerRules.genFresh Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) :
    GFact.Fr s ∈ filterLinear (dt[p]'hp).premise := by
  have hs : s = (dt[p]'hp).theory.normTerm
      (AttackerRules.x.eval (dt[p]'hp).valuation) := by
    rw [GStep.conclusion, hgf] at hconcl
    simp only [AttackerRules.genFresh, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
      GFact.mapTerms, GFactPattern.eval] at hconcl
    exact (GFact.KU.injEq .. ▸ hconcl)
  rw [hs]
  refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
  rw [GStep.premise, hgf]
  simp only [AttackerRules.genFresh, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFactPattern.eval]

/-- **`gen_fresh` rule-out.**  A `gen_fresh` step concluding `KU(s)` consumes
`Fr s`; if any *other* (non-`gen_fresh`) step also consumes `Fr s`, that violates
freshness (`fresh_consumed_unique` makes the two consumers the same step, yet they
fire different rules).  Directly `False` — the covering branch is discharged by
supplying the protocol's `Fr(s)`-consumption. -/
theorem AttackerRules.genFresh_not_producer {registry : GRuleRegistry Sig}
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {p q : Nat} (hp : p < dt.length) (hq : q < dt.length)
    (hgf : (dt[p]'hp).lawfulRule = AttackerRules.genFresh Sig) {s : Sig.GTerm}
    (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion)
    (hqcons : GFact.Fr s ∈ filterLinear (dt[q]'hq).premise)
    (hqrule : (dt[q]'hq).lawfulRule ≠ AttackerRules.genFresh Sig) : False := by
  have hpq : q = p := fresh_consumed_unique hwf htr hfu hq hp hqcons
    (AttackerRules.genFresh_consumes_fresh hp hgf hconcl)
  subst hpq
  exact hqrule hgf

/-- **`kuApply` rule-out.**  A construction step `kuApply[f]` concludes
`KU(func f …)`, so the term it produces is a function application — never a fresh
`s` (`IsFresh.not_func`).  This is the generic "function-application conclusion
cannot produce a fresh fact" rule-out (the same shape rules out the protocol's
`Out(senc …)` for `Out(s)`). -/
theorem AttackerRules.kuApply_not_producer {f : Sig.FunSym} {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) (hku : (dt[p]'hp).lawfulRule.rule = AttackerRules.kuApplyRule Sig f)
    (hfs : (dt[p]'hp).theory.FreshSafe)
    {s : Sig.GTerm} (hconcl : GFact.KU s ∈ (dt[p]'hp).conclusion) (hfresh : s.IsFresh) : False := by
  rw [GStep.conclusion, hku] at hconcl
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFactPattern.eval, GTermPattern.eval_func] at hconcl
  have hs := GFact.KU.injEq .. ▸ hconcl
  rw [hs] at hfresh
  exact (dt[p]'hp).theory.normFunc_not_fresh hfs _ _ hfresh

/-- **`kuApply` under the weak freshness law.**  When the theory is not `FreshSafe`
(unit, nilpotence or destructor equations), normalization may *expose* a fresh atom
that was already sitting in an argument — `x ⊕ 0 = x` at `x := ~n`.  So a `kuApply[f]`
step really can conclude `KU(~n)`, and the rule-out above is unavailable.

What survives is the weak law `GTheory.normFreshOccurs` ("normalization may expose a
fresh atom, never invent one"), which hands back a **premise** of that very step
carrying `~n` as a subterm.  No hypothesis on the theory is needed: every `GTheory`
satisfies the weak law by construction. -/
theorem AttackerRules.kuApply_fresh_premise {f : Sig.FunSym} {dt : GDetailedTrace Sig}
    {p : Nat} (hp : p < dt.length)
    (hku : (dt[p]'hp).lawfulRule.rule = AttackerRules.kuApplyRule Sig f)
    {n : Nat} (hconcl : GFact.KU (.fresh n) ∈ (dt[p]'hp).conclusion) :
    ∃ u : Sig.GTerm, GFact.KU u ∈ (dt[p]'hp).premise ∧
      (GTerm.fresh n : Sig.GTerm).IsSubterm u := by
  set step := dt[p]'hp with hstep
  rw [GStep.conclusion, hku] at hconcl
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFactPattern.eval, GTermPattern.eval_func] at hconcl
  have hs : step.theory.normTerm
      (.func f (((List.range (Sig.funArity f)).map fun i => GTermPattern.metaVar ⟨i⟩).map
        (GTermPattern.eval · step.valuation)))
      = GTerm.fresh n := (GFact.KU.injEq .. ▸ hconcl).symm
  obtain ⟨a, ha, hsub⟩ := step.theory.normFreshOccurs _ _ _ hs
  refine ⟨step.theory.normTerm a, ?_, hsub⟩
  rw [GStep.mem_premise, hku]
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨i, hi, rfl⟩ := hq
  refine ⟨GFactPattern.KU (.metaVar ⟨i⟩), ?_, ?_⟩
  · simp only [AttackerRules.kuApplyRule, List.mem_map, List.map_map]
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  · simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval]

end Tamalean.Core
