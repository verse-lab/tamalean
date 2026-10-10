import Tamalean.Engine.Proof.Sources.FreshSourcesWeak
import Tamalean.Core.Proof.Sources.AtomicSourcesSound
import Tamalean.Core.Proof.Sources.FreshChase

/-!
# The atomic `KU` source for every theory: the proofs

The realization argument of the atomic `KU` sources, independent of the theory's guard, and their
certificates.  The code they are about is in `FreshSourcesWeak.lean`.
-/

namespace Tamalean.Core.AtomicSources

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.DerivedSources

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The realization argument, independent of the guard.**  Given a realized context in
which `KU t` is known at `querySlot`, and an honest-freshness witness for the value of
`t`, one of the two weak cases is realized — by `honestFresh_KU_source_KD_or_super`, with
no hypothesis on the theory.  In the "super" case the fresh metavariable is valued at the
earlier-known superterm; every context metavariable lies below the supply, so the
context's own valuation is undisturbed. -/
theorem honestFreshKUWeakCases_realized {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {next : Supply} (hnext : next.Bounds ctx)
    {t : Sig.GTermPattern} {querySlot : TimeMetaId}
    (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (huse : HonestFreshUse dt (registry.theory.normTerm (t.eval tv))) :
    ∃ sourceCase ∈ honestFreshKUWeakCases t next,
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hKU
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
  rcases honestFresh_KU_source_KD_or_super hstd hwf htr hfu hpre huse hKU'
    with hKD | ⟨u, hu, _hsub⟩
  · -- coerced from `KD`: the query's own valuation realizes the case
    refine ⟨{ description := "honest fresh value learned via KD",
              ingredientFacts := [.KD t] }, by simp [honestFreshKUWeakCases], ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hnext hq ?_ rfl
    intro G hG
    simp only [List.mem_singleton] at hG
    subst G
    simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hKD
  · -- collapsed out of `u`: one fresh metavariable, valued `u`
    refine ⟨{ description := "honest fresh value collapsed out of an earlier-known term",
              ingredientFacts := [.KU (.metaVar ⟨next.term⟩)] },
      by simp [honestFreshKUWeakCases], ?_⟩
    refine FactSourceCase.realized_of_reachable _ tv iv hπ henv hnext hq
      (tv.set ⟨next.term⟩ u) ?_ ?_ rfl
    · intro c hc id hid
      have hlt := hnext.term_lt hc hid
      simp only [TermValuation.set]
      rw [ite_eq_right]
      intro h; subst h; simp at hlt
    · intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, TermValuation.set, registry.theory.normTerm_idempotent] using hu

/-! ## The weak refinement -/

/-- The certificate of `honestFreshKURefinedWeak`. -/
theorem honestFreshKURefinedWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) :
    (honestFreshKURefinedWeak registry hstd hwf t).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  simp only [honestFreshKUWeakAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
      exact honestFreshKUWeakCases_realized hstd hwf htr hfu hπ henv hnext hknow
        (honestFreshUse_of_slot henv hslot)

/-- The certificate of `honestFreshKUSourcesWeak`. -/
theorem honestFreshKUSourcesWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) :
    (honestFreshKUSourcesWeak registry hstd hwf).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefinedWeak_sound registry hstd hwf _)

/-! ## The chased refinement: `KD ?u` instead of `KU ?u`

Requires the subterm freshness law `NormFreshSubterm` of the carrier.  Everything else —
the guard, the `Standard`/`frFromFresh` hypotheses, the fresh-metavariable allocation —
is exactly as in the weak refinement above. -/

/-- **The realization argument, independent of the guard.**  By
`FreshChase.honestFresh_KU_source_KD_chased'` the query's value `t` sits inside some `u`
with `KD u` reachable strictly before the query slot.  If `u` is `t` itself the first case
is realized at the context's own valuation; otherwise the second, with the fresh
metavariable valued at `u` — every context metavariable lies below the supply, so the
context's own valuation is undisturbed. -/
theorem honestFreshKUChasedCases_realized {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {next : Supply} (hnext : next.Bounds ctx)
    {t : Sig.GTermPattern} {querySlot : TimeMetaId}
    (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (huse : HonestFreshUse dt (registry.theory.normTerm (t.eval tv))) :
    ∃ sourceCase ∈ honestFreshKUChasedCases t next,
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
    simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hKU
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
  obtain ⟨u, _hsubu, hKD⟩ :=
    FreshChase.honestFresh_KU_source_KD_chased' hstd hwf hsub htr hfu hpre huse hKU'
  by_cases hut : u = registry.theory.normTerm (t.eval tv)
  · -- the chase bottomed out at `KD t` itself: the query's own valuation realizes the case
    subst hut
    refine ⟨{ description := "honest fresh value learned via KD",
              ingredientFacts := [.KD t] }, by simp [honestFreshKUChasedCases], ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hnext hq ?_ rfl
    intro G hG
    simp only [List.mem_singleton] at hG
    subst G
    simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hKD
  · -- collapsed out of `u`: one fresh metavariable, valued `u`
    refine ⟨{ description := "honest fresh value collapsed out of an earlier-known term",
              ingredientFacts := [.KD (.metaVar ⟨next.term⟩)] },
      by simp [honestFreshKUChasedCases], ?_⟩
    refine FactSourceCase.realized_of_reachable _ tv iv hπ henv hnext hq
      (tv.set ⟨next.term⟩ u) ?_ ?_ rfl
    · intro c hc id hid
      have hlt := hnext.term_lt hc hid
      simp only [TermValuation.set]
      rw [ite_eq_right]
      intro h; subst h; simp at hlt
    · intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, TermValuation.set, registry.theory.normTerm_idempotent] using hKD

/-- The certificate of `honestFreshKURefinedChased`. -/
theorem honestFreshKURefinedChased_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm)
    (t : Sig.GTermPattern) :
    (honestFreshKURefinedChased registry hstd hwf hsub t).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  simp only [honestFreshKUChasedAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
      exact honestFreshKUChasedCases_realized hstd hwf hsub htr hfu hπ henv hnext hknow
        (honestFreshUse_of_slot henv hslot)

/-- The certificate of `honestFreshKUSourcesChased`. -/
theorem honestFreshKUSourcesChased_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm) :
    (honestFreshKUSourcesChased registry hstd hwf hsub).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefinedChased_sound registry hstd hwf hsub _)

end Tamalean.Core.AtomicSources
