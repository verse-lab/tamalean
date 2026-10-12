import Tamalean.Engine.Proof.Sources.AtomicSources
import Tamalean.Core.Proof.Sources.DerivedSourcesSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Sources.Deduction

/-!
# Derived sources for atomic attacker facts: the proofs

The certificates of the atomic `KU` sources, under a fresh-safe and under a weak theory.  The code
they are about is in `AtomicSources.lean`.
-/

namespace Tamalean.Core.AtomicSources

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.DerivedSources

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The context guard -/

theorem ne_genFresh_of_isGenFreshRule_false {R : GLawfulProtocolRule Sig}
    (h : isGenFreshRule R = false) : R ≠ AttackerRules.genFresh Sig := by
  intro heq
  rw [isGenFreshRule, heq] at h
  simp at h

/-- What the guard witnesses: the `Fr` consumption constraint, and a recorded non-`gen_fresh`
rule at the same slot. -/
theorem honestFreshSlot_mem {t : Sig.GTermPattern} {ctx : Ctx Sig} {slot : TimeMetaId}
    (h : honestFreshSlot? t ctx = some slot) :
    Constraint.frPremise t slot ∈ ctx ∧
      ∃ R, Constraint.ruleAt R slot ∈ ctx ∧ isGenFreshRule R = false := by
  have hmem := List.mem_of_mem_head? h
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | frPremise t' slot' =>
      simp only at heq
      split at heq
      next hcond =>
        simp only [Option.some.injEq] at heq
        subst heq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨rfl, hany⟩ := hcond
        obtain ⟨c', hc', hc'eq⟩ := List.any_eq_true.mp hany
        cases c' with
        | ruleAt R slot'' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc'eq
            obtain ⟨rfl, hgf⟩ := hc'eq
            exact ⟨hc, R, hc', hgf⟩
        | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
            | conclusionAt _ _ | kdChain _ _ _ _ | node _ _
            | edge _ _ _ _ | chain _ _ _ _ | irreducible _ =>
            simp at hc'eq
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ | conclusionAt _ _
      | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ => simp at heq

/-- The guard really does witness an honest freshness use. -/
theorem honestFreshUse_of_slot {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {t : Sig.GTermPattern} {slot : TimeMetaId} (h : honestFreshSlot? t ctx = some slot) :
    HonestFreshUse dt (registry.theory.normTerm (t.eval tv)) := by
  obtain ⟨hfr, R, hrule, hgf⟩ := honestFreshSlot_mem h
  obtain ⟨hlen, hfrPrem⟩ := henv _ hfr
  obtain ⟨_hlen', hruleEq⟩ := henv _ hrule
  refine ⟨iv slot, hlen, ?_, ?_⟩
  · simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hfrPrem
  rw [hruleEq]
  exact ne_genFresh_of_isGenFreshRule_false hgf

/-! ## The generic source -/

/-- **The atomic `KU` source.**  For an honestly consumed fresh atom, the only immediate source
of construction knowledge is the `KD → KU` coercion: `pub` needs a constant, `kuApply` needs a
function application, and `gen_fresh` would have to consume a freshness resource that the honest
step already consumed. -/
theorem honestFresh_KU_source_KD {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    ReachableFactBefore registry dt i (GFact.KD t) := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU t) = GFact.KU t := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have htNorm : registry.theory.normTerm t = t := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: the `KD` fact was a premise, hence available in the reachable pre-state
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm
        ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm
          ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, htNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh).elim
  · exact (AttackerRules.kuApply_not_producer hp hku
      (registry.step_freshSafe htr hp hfs) hconcl hfresh).elim

/-- **The atomic `KU` source under a weak theory.**  Drop `FreshSafe` and the `kuApply`
case no longer dies: with a unit, nilpotence or destructor equation a construction step
really can *expose* the honest nonce that was sitting inside one of its arguments
(`~n ⊕ 0 = ~n`).  What `AttackerRules.kuApply_fresh_premise` still delivers is a premise
`KU u` of that very step with `t` a subterm of `u`, and premises are available in the
reachable pre-state — hence the second disjunct.

This is the twin of `honestFresh_KU_source_KD` that holds for **every** `GTheory`: no
hypothesis on the normalizer at all.  A `FreshSafe` theory recovers the one-disjunct
statement, because there the `kuApply` branch is impossible outright. -/
theorem honestFresh_KU_source_KD_or_super {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD t) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧ t.IsSubterm u := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hKUNorm : registry.theory.normFact (GFact.KU t) = GFact.KU t := by
    rcases hKU with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  have htNorm : registry.theory.normTerm t = t := by
    simpa [registry.theory.normFact_eq, GFact.mapTerms] using hKUNorm
  have hfresh : t.IsFresh := HonestFreshUse.isFresh hstd.1 htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  have hthy : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rcases ku_producer_classification hstd hrule hconcl with
      hcoerce | hpub | hgenFresh | ⟨f, hku⟩
  · -- coerce: exactly as in the `FreshSafe` proof
    left
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = (dt[p]'hp).theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
          GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]; simp [AttackerRules.coerce]
      · simp [GFactPattern.evalT, GFactPattern.eval,
          (dt[p]'hp).theory.normFact_eq, GFact.mapTerms,
          AttackerRules.x, AttackerRules.x_id, ht]
    exact ⟨p, hpi, state0, hpre0, by
      simpa [registry.theory.normFact_eq, GFact.mapTerms, htNorm] using
        htrans.premise_avail _ hKDPrem⟩
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer hwf htr hfu hp hq hgenFresh hconcl
      hqcons hqnotGenFresh).elim
  · -- the branch the strong law used to kill: a superterm premise survives
    right
    obtain ⟨n, rfl⟩ : ∃ n, t = GTerm.fresh n := by
      cases t with
      | fresh n => exact ⟨n, rfl⟩
      | const _ => simp [GTerm.IsFresh] at hfresh
      | func _ _ => simp [GTerm.IsFresh] at hfresh
    obtain ⟨u, huprem, husub⟩ := AttackerRules.kuApply_fresh_premise hp hku hconcl
    have hunorm : registry.theory.normFact (GFact.KU u) = GFact.KU u := by
      have := (dt[p]'hp).premise_normalized _ huprem
      rwa [hthy] at this
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    exact ⟨u, ⟨p, hpi, state0, hpre0, by rw [hunorm]; exact htrans.premise_avail _ huprem⟩, husub⟩

/-- The certificate of `honestFreshKURefined`. -/
theorem honestFreshKURefined_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hfs : registry.theory.FreshSafe) (t : Sig.GTermPattern) :
    (honestFreshKURefined registry hstd hwf hfs t).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  simp only [honestFreshKUAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
      obtain ⟨state, hpre, hKU⟩ := henv _ hknow
      have huse := honestFreshUse_of_slot henv hslot
      have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKU
      have hKD := honestFresh_KU_source_KD hstd hwf htr hfu hpre huse hKU' hfs
      refine ⟨{ description := "honest fresh value learned via KD",
                ingredientFacts := [.KD t], derivation := some .lift }, by simp, ?_⟩
      refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hnext
        (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])) ?_ rfl
      intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [GFactPattern.evalT, registry.theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms] using hKD

/-- The certificate of `honestFreshKUSources`. -/
theorem honestFreshKUSources_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafe := by exact GTheory.freshSafe_of_flag _ rfl) :
    (honestFreshKUSources registry hstd hwf hfs).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined (honestFreshKURefined_sound registry hstd hwf hfs _)

end Tamalean.Core.AtomicSources
