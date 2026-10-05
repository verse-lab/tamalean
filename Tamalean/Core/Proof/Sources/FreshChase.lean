import Tamalean.Core.Proof.Sources.AtomicSourcesSound
import Tamalean.Core.Theory.FreshSubtermSound

/-!
# Chasing an honest nonce's `KU` down to a `KD` fact

`honestFresh_KU_source_KD_or_super` (in `AtomicSources`) is the atomic `KU` source that holds
for **every** theory: an honestly consumed nonce `~n` known upward was either coerced from
`KD ~n`, or — under a collapse rule such as `exp(x, one) = x` or `x ⊕ 0 = x` — *exposed* by a
construction step from an earlier `KU u` with `~n ⊑ u`.  That second disjunct is a branch the
backward search cannot close: `u` is a fresh metavariable.

This file **iterates** the second disjunct.  By strong induction on the trace index, every `KU v`
with `~n ⊑ v` bottoms out at a `KD u` with `~n ⊑ u`, strictly earlier — a fact the anchoring
layer can trace to a protocol output.  Generalizing the query from `~n` itself to any `v` with
`~n ⊑ v` is what makes the induction go through: the construction step's premise `KU a` only
guarantees `~n ⊑ a`, not `a = ~n`.

## The one law the theory supplies

The weak freshness law `NormFreshOccurs` every `GTheory` carries only speaks about a normal form
that *is* `~n`.  Chasing a `KU v` with `~n` merely *inside* `v` needs its subterm form,
`NormFreshSubterm`: a fresh atom occurring in the normal form of `f(args)` already occurred in the
normal form of some argument.  It is a per-theory obligation of the same shape and size as the
alien-head law `NormOpaqueOccurs` (`Tamalean/Theories/DHGroup/Sources.lean`, `Xor/Sources.lean`).

**Reconciliation note.**  `NormFreshSubterm` is being proved for the shipped theories in a
parallel development that also defines it; the copy below is local to this namespace so the two
files do not clash.  Once the canonical definition lands in `Tamalean.Core`, delete the local one —
every use here resolves to `Tamalean.Core.NormFreshSubterm` by namespace lookup.
-/

namespace Tamalean.Core.FreshChase

open Tamalean.Core Tamalean.Core.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## Subterm facts about fresh atoms -/

/-- A fresh atom is never inside a constant. -/
theorem fresh_not_subterm_const {n : Nat} {c : String} :
    ¬ (GTerm.fresh n : Sig.GTerm).IsSubterm (.const c) := by
  intro h; cases h

/-- A fresh atom inside a fresh atom is that atom. -/
theorem fresh_subterm_fresh {n m : Nat}
    (h : (GTerm.fresh n : Sig.GTerm).IsSubterm (.fresh m)) : m = n := by
  cases h; rfl

/-- Weakening the bound of `ReachableFactBefore`.  (`KeyedExtraction` has the same lemma as
`ReachableFactBefore.mono`; restated privately to keep this file's imports at
`AtomicSources`.) -/
private theorem reachableFactBefore_mono {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} {i j : Nat} (hij : i ≤ j) {f : GFact Sig}
    (h : ReachableFactBefore registry dt i f) : ReachableFactBefore registry dt j f := by
  obtain ⟨k, hk, hstate⟩ := h
  exact ⟨k, Nat.lt_of_lt_of_le hk hij, hstate⟩

/-! ## The construction step, generalized to a subterm query -/

/-- **`kuApply` under the subterm law.**  `AttackerRules.kuApply_fresh_premise` handles a
construction step concluding `KU ~n` itself; the chase needs the step concluding any `KU v`
with `~n ⊑ v`.  Under `NormFreshSubterm` the step has a premise `KU u` with `~n ⊑ u`. -/
theorem kuApply_subterm_premise {g : Sig.FunSym} {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length)
    (hku : (dt[p]'hp).lawfulRule.rule = AttackerRules.kuApplyRule Sig g)
    (hsub : NormFreshSubterm (dt[p]'hp).theory.normTerm)
    {n : Nat} {v : Sig.GTerm} (hv : (GTerm.fresh n : Sig.GTerm).IsSubterm v)
    (hconcl : GFact.KU v ∈ (dt[p]'hp).conclusion) :
    ∃ u : Sig.GTerm, GFact.KU u ∈ (dt[p]'hp).premise ∧
      (GTerm.fresh n : Sig.GTerm).IsSubterm u := by
  set step := dt[p]'hp with hstep
  rw [GStep.conclusion, hku] at hconcl
  simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_singleton, GFactPattern.evalT, GTheory.normFact_eq,
    GFact.mapTerms, GFactPattern.eval, GTermPattern.eval_func] at hconcl
  have hs : step.theory.normTerm
      (.func g (((List.range (Sig.funArity g)).map fun i => GTermPattern.metaVar ⟨i⟩).map
        (GTermPattern.eval · step.valuation)))
      = v := (GFact.KU.injEq .. ▸ hconcl).symm
  rw [← hs] at hv
  obtain ⟨a, ha, hsub'⟩ := hsub _ _ _ hv
  refine ⟨step.theory.normTerm a, ?_, hsub'⟩
  rw [GStep.mem_premise, hku]
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨q, hq, rfl⟩ := ha
  obtain ⟨i, hi, rfl⟩ := hq
  refine ⟨GFactPattern.KU (.metaVar ⟨i⟩), ?_, ?_⟩
  · simp only [AttackerRules.kuApplyRule, List.mem_map, List.map_map]
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  · simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval]

/-! ## The chase -/

/-- **Chasing an honest nonce to deconstruction knowledge.**  If `~n` is honestly consumed and
the attacker knows upward some `v` containing `~n`, then he earlier knew *downward* some `u`
containing `~n`.  Strong induction on the trace index over the four `KU` producers of a
standard registry:

* `coerce` — its premise is `KD v`; take `u := v`.
* `pub` — concludes only constants, and `~n ⊑ const` is impossible.
* `gen_fresh` — consumes `Fr v` with `v` fresh, so `v = ~n`; but the honest step already consumed
  `Fr ~n`, and a freshness resource is consumed once.
* `kuApply g` — under `NormFreshSubterm` some premise `KU a` has `~n ⊑ a`; it sits in the pre-state
  at the strictly earlier producing index, where the induction hypothesis applies.

The `KD u` is reachable strictly before `i` — `ReachableFactBefore` is strict — so the derived
source case gets its ordering edge as usual. -/
theorem honestFresh_KU_chase {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {n : Nat} (huse : HonestFreshUse dt (.fresh n))
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {v : Sig.GTerm} (hv : (GTerm.fresh n).IsSubterm v) (hKU : GFact.KU v ∈ state) :
    ∃ u : Sig.GTerm, (GTerm.fresh n).IsSubterm u ∧
      ReachableFactBefore registry dt i (GFact.KD u) := by
  induction i using Nat.strongRecOn generalizing state v with
  | _ i ih =>
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU v) = GFact.KU v := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have hvNorm : registry.theory.normTerm v = v := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  have hthy : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  have hdec : ∃ s₁ s₂, GSteps registry initialState (dt.take p) s₁ ∧
      GTransition registry s₁ (dt[p]'hp) s₂ := by
    obtain ⟨_final, hsteps⟩ := htr
    exact hsteps.decompose hp
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hdec
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨g, hku⟩
  · -- coerce: `KD v` was a premise, hence available in the reachable pre-state
    have ht : (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = v := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : v = (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD v ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨v, hv, p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, hvNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · -- pub: `v` is a constant, which has no fresh subterm
    have hconst := AttackerRules.pub_concludes_const hp hpub hconcl hside
    exfalso
    cases v with
    | const c => exact fresh_not_subterm_const hv
    | fresh _ => simp [GTerm.IsConst] at hconst
    | func _ _ => simp [GTerm.IsConst] at hconst
  · -- gen_fresh: `v` is fresh, so `v = ~n`, and the honest step already consumed `Fr ~n`
    have hFr := htrans.premise_avail _
      (Multiset.mem_filter.mp
        (AttackerRules.genFresh_consumes_fresh hp hgenFresh hconcl)).1
    have hfresh := reachable_Fr_isFresh registry hstd.1 hpre0 hFr
    exfalso
    obtain ⟨m, rfl⟩ : ∃ m, v = GTerm.fresh m := by
      cases v with
      | fresh m => exact ⟨m, rfl⟩
      | const _ => simp [GTerm.IsFresh] at hfresh
      | func _ _ => simp [GTerm.IsFresh] at hfresh
    obtain rfl := fresh_subterm_fresh hv
    obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh
  · -- kuApply: a premise still contains `~n`; recurse at the producing index
    have hsub' : NormFreshSubterm (dt[p]'hp).theory.normTerm := by
      rw [hthy]; exact hsub
    obtain ⟨w, hwprem, hwsub⟩ := kuApply_subterm_premise hp hku hsub' hv hconcl
    have hwKU : GFact.KU w ∈ state0 := htrans.premise_avail _ hwprem
    obtain ⟨u, husub, hreach⟩ := ih p hpi hpre0 hwsub hwKU
    exact ⟨u, husub, reachableFactBefore_mono (Nat.le_of_lt hpi) hreach⟩

/-- **The atomic `KU` source, chased.**  The statement a source refinement consumes: the
attacker's upward knowledge of an honest nonce `~n` traces back to downward knowledge of some
term containing it, strictly earlier.  This is `honestFresh_KU_source_KD_or_super` with its
open-ended second disjunct closed off — over any theory satisfying `NormFreshSubterm`, and
without `FreshSafe`. -/
theorem honestFresh_KU_source_KD_chased {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {n : Nat} (huse : HonestFreshUse dt (.fresh n))
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (.fresh n) ∈ state) :
    ∃ u : Sig.GTerm, (GTerm.fresh n).IsSubterm u ∧
      ReachableFactBefore registry dt i (GFact.KD u) :=
  honestFresh_KU_chase hstd hwf hsub htr hfu huse hpre (.refl _) hKU

/-- The same, phrased over an arbitrary honestly consumed term `t` — the interface of
`honestFresh_KU_source_KD_or_super`.  (`t` is a fresh atom by `HonestFreshUse.isFresh`.) -/
theorem honestFresh_KU_source_KD_chased' {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state) :
    ∃ u : Sig.GTerm, t.IsSubterm u ∧ ReachableFactBefore registry dt i (GFact.KD u) := by
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨n, rfl⟩ : ∃ n, t = GTerm.fresh n := by
    cases t with
    | fresh n => exact ⟨n, rfl⟩
    | const _ => simp [GTerm.IsFresh] at hfresh
    | func _ _ => simp [GTerm.IsFresh] at hfresh
  exact honestFresh_KU_source_KD_chased hstd hwf hsub htr hfu huse hpre hKU


end Tamalean.Core.FreshChase
