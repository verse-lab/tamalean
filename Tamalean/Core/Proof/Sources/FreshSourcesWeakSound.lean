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

/-- **The realization argument, independent of the guard.**  Given a realized context in
which `KU t` is known at `querySlot`, and an honest-freshness witness for the value of
`t`, one of the two weak cases is realized — by `honestFresh_KU_source_KD_or_super`, with
no hypothesis on the theory.  In the "super" case the fresh metavariable is valued at the
earlier-known superterm; every context metavariable lies below the ceiling, so the
context's own valuation is undisturbed. -/
theorem honestFreshKUWeakCases_realized {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {t : Sig.GTermPattern} {querySlot : TimeMetaId}
    (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (huse : HonestFreshUse dt (registry.theory.normTerm (t.eval tv))) :
    ∃ sourceCase ∈ honestFreshKUWeakCases t ctx,
      CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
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
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq ?_ rfl
    intro G hG
    simp only [List.mem_singleton] at hG
    subst G
    simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hKD
  · -- collapsed out of `u`: one fresh metavariable, valued `u`
    refine ⟨{ description := "honest fresh value collapsed out of an earlier-known term",
              ingredientFacts := [.KU (.metaVar ⟨ctxTermCeil ctx⟩)] },
      by simp [honestFreshKUWeakCases], ?_⟩
    refine FactSourceCase.realized_of_reachable _ tv iv henv hq
      (tv.set ⟨ctxTermCeil ctx⟩ u) ?_ ?_ rfl
    · intro c hc id hid
      have hlt := le_ctxTermCeil_of_mem hc hid
      simp only [TermValuation.set]
      rw [ite_eq_right]
      intro h; subst h; simp at hlt
    · intro G hG
      simp only [List.mem_singleton] at hG
      subst G
      simpa [ReachableFactBefore, GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval, TermValuation.set, registry.theory.normTerm_idempotent] using hu

/-! ## The literal-guard refinement -/

/-- The certificate of `honestFreshKURefinedWeak`. -/
theorem honestFreshKURefinedWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) :
    (honestFreshKURefinedWeak registry hstd hwf t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUWeakAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      exact honestFreshKUWeakCases_realized hstd hwf htr hfu henv hknow
        (honestFreshUse_of_slot henv hslot)

/-- The certificate of `honestFreshKUSourcesWeak`. -/
theorem honestFreshKUSourcesWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) :
    (honestFreshKUSourcesWeak registry hstd hwf).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefinedWeak_sound registry hstd hwf _)

/-! ## The alias-aware refinement -/

/-- The certificate of `honestFreshKUAliasedRefinedWeak`. -/
theorem honestFreshKUAliasedRefinedWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    (honestFreshKUAliasedRefinedWeak registry hstd hwf inj hinj t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUAliasedWeakAlternatives] at hcases
  cases hslot : honestFreshSlotAliased? inj t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      exact honestFreshKUWeakCases_realized hstd hwf htr hfu henv hknow
        (honestFreshUseAliased_of_slot hinj henv hslot)

/-- The certificate of `honestFreshKUAliasedSourcesWeak`. -/
theorem honestFreshKUAliasedSourcesWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) :
    (honestFreshKUAliasedSourcesWeak registry hstd hwf inj hinj).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKUAliasedRefinedWeak_sound registry hstd hwf inj hinj _)

/-! ## The chased refinement: `KD ?u` instead of `KU ?u`

Requires the subterm freshness law `NormFreshSubterm` of the carrier.  Everything else —
the guards, the `Standard`/`frFromFresh` hypotheses, the fresh-metavariable allocation —
is exactly as in the weak refinement above. -/

/-- **The realization argument, independent of the guard.**  By
`FreshChase.honestFresh_KU_source_KD_chased'` the query's value `t` sits inside some `u`
with `KD u` reachable strictly before the query slot.  If `u` is `t` itself the first case
is realized at the context's own valuation; otherwise the second, with the fresh
metavariable valued at `u` — every context metavariable lies below the ceiling, so the
context's own valuation is undisturbed. -/
theorem honestFreshKUChasedCases_realized {registry : GRuleRegistry Sig}
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {t : Sig.GTermPattern} {querySlot : TimeMetaId}
    (hknow : Constraint.factInState (.KU t) querySlot ∈ ctx)
    (huse : HonestFreshUse dt (registry.theory.normTerm (t.eval tv))) :
    ∃ sourceCase ∈ honestFreshKUChasedCases t ctx,
      CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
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
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq ?_ rfl
    intro G hG
    simp only [List.mem_singleton] at hG
    subst G
    simpa [GFactPattern.evalT, registry.theory.normFact_eq,
      GFactPattern.eval, GFact.mapTerms] using hKD
  · -- collapsed out of `u`: one fresh metavariable, valued `u`
    refine ⟨{ description := "honest fresh value collapsed out of an earlier-known term",
              ingredientFacts := [.KD (.metaVar ⟨ctxTermCeil ctx⟩)] },
      by simp [honestFreshKUChasedCases], ?_⟩
    refine FactSourceCase.realized_of_reachable _ tv iv henv hq
      (tv.set ⟨ctxTermCeil ctx⟩ u) ?_ ?_ rfl
    · intro c hc id hid
      have hlt := le_ctxTermCeil_of_mem hc hid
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
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUChasedAlternatives] at hcases
  cases hslot : honestFreshSlot? t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      exact honestFreshKUChasedCases_realized hstd hwf hsub htr hfu henv hknow
        (honestFreshUse_of_slot henv hslot)

/-- The certificate of `honestFreshKUSourcesChased`. -/
theorem honestFreshKUSourcesChased_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm) :
    (honestFreshKUSourcesChased registry hstd hwf hsub).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefinedChased_sound registry hstd hwf hsub _)

/-- The certificate of `honestFreshKUAliasedRefinedChased`. -/
theorem honestFreshKUAliasedRefinedChased_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    (honestFreshKUAliasedRefinedChased registry hstd hwf hsub inj hinj t).Sound := by
  intro dt htr hfu ctx cases hcases querySlot hknow hreal
  simp only [honestFreshKUAliasedChasedAlternatives] at hcases
  cases hslot : honestFreshSlotAliased? inj t ctx with
  | none => rw [hslot] at hcases; simp at hcases
  | some freshSlot =>
      rw [hslot] at hcases
      simp only [Option.some.injEq] at hcases
      subst cases
      obtain ⟨tv, iv, henv⟩ := hreal
      exact honestFreshKUChasedCases_realized hstd hwf hsub htr hfu henv hknow
        (honestFreshUseAliased_of_slot hinj henv hslot)

/-- The certificate of `honestFreshKUAliasedSourcesChased`. -/
theorem honestFreshKUAliasedSourcesChased_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) :
    (honestFreshKUAliasedSourcesChased registry hstd hwf hsub inj hinj).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKUAliasedRefinedChased_sound registry hstd hwf hsub inj hinj _)

end Tamalean.Core.AtomicSources
