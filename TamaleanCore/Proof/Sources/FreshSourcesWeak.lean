import TamaleanCore.Proof.Sources.AtomicSources
import TamaleanCore.Proof.Sources.FreshChase

/-!
# The atomic `KU` source refinement, for **every** theory

`AtomicSources.honestFreshKUSources` packages the one-disjunct law
`honestFresh_KU_source_KD` — an honestly consumed fresh atom is `KU`-known only by coercion
from `KD` — and therefore needs `registry.theory.FreshSafe`.  Over a carrier with a collapse
rule (`exp(x, one) = x`, `x ⊕ 0 = x`) that law is false: a `kuApply` step can *expose* the
nonce that was sitting inside one of its arguments, so the refinement cannot be built and a
refutation dies in source analysis.

The two-disjunct law `honestFresh_KU_source_KD_or_super` holds for every `GTheory`: the
second disjunct is an earlier-known `KU u` with the queried atom a subterm of `u`.  This
file packages it as a `RefinedSources` the checked search can engage, with **no**
hypothesis on the normalizer.  Tamarin confines the same collapse to explicit `K↓`
deconstruction rules; here the "super" disjunct is the accounting for it.

## How the second disjunct becomes a source case

The superterm `u` is existential — nothing in the context names it — so its case carries
one ingredient fact `KU ?u` at a **fresh metavariable** allocated above the context's
ceiling (`ctxTermCeil ctx`), exactly as the "collapsed out of an earlier-known term" case
of `TamaleanDHExample.SourcesGroup.nonExpKUAlternatives` does.  The subterm relation
`t ⊑ ?u` is *not* recorded: the constraint vocabulary (`Constraint`: `formula`,
`frPremise`, `factInState`, `premiseAt`, `termCondition` with `isFresh`/`isConst`, and
`ruleAt`) has no subterm or extractable atom, and `FactSourceCase` carries only
`ingredientFacts`.  So the subterm fact lives in the soundness proof alone, where it is
simply discarded.  This is the strongest thing the vocabulary can say today; the case is
sound but open — the branch a per-theory deconstruction analysis has to close.

## The chased refinement: the second case as a `KD` fact

The "super" case above is open because `KU ?u` loops straight back into `KU` analysis.
`FreshChase.honestFresh_KU_source_KD_chased'` iterates the super disjunct down the trace —
under the subterm freshness law `NormFreshSubterm` — until it bottoms out at **downward**
knowledge: `∃ u ⊒ t, KD u` reachable strictly earlier.  The second section of this file
packages *that* statement (`honestFreshKUSourcesChased`): same guard, same
`Standard`/`frFromFresh` hypotheses, plus `hsub : NormFreshSubterm registry.theory.normTerm`
(available generically for every composable rewrite theory, `FreshSubterm.lean`), and its
second case carries `KD ?u` instead of `KU ?u`.  `KD` facts are the input of the
output-anchoring layer (`DerivedSources.kd_extractable_of_out_gated`,
`anchoredReceived_sound`), which traces them to protocol outputs — a finite enumeration,
where Tamarin's `case Reg`-style conclusions come from — whereas `KU ?u` loops straight
back into `KU` analysis.

Two limits remain.  The subterm relation `t ⊑ ?u` is still not recorded in the context
(same vocabulary limitation as above); the realization proof uses it only to pick the first
case when the chase bottomed out at `KD t` itself.  And the anchoring layer is gated on
`anchorGate` — a syntactic or constructor-structural carrier — which the DH carriers do
not pass; there a bare-metavariable `KD ?u` has no refinement at all, so the search
reports the branch as a dead end at a missing source instead of looping.  The weak (`KU`-case)
refinement is kept untouched.

## Structure

The realization argument is factored out of the guard: `honestFreshKUWeakCases_realized`
takes an `HonestFreshUse` witness for the query's own value and produces a realized case.
The literal guard (`honestFreshSlot?`) and the alias-aware guard
(`honestFreshSlotAliased?`) each supply that witness through their existing lemmas
(`honestFreshUse_of_slot`, `honestFreshUseAliased_of_slot`), unchanged, so both weak
refinements are a few lines.  `honestFreshKUAlternatives` and the strong refinements are
untouched: they stay valid for `FreshSafe` carriers, with one branch fewer.
-/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-- The two surviving cases: coerced from `KD`, or collapsed out of an earlier-known term
named by one fresh metavariable above the context's ceiling. -/
def honestFreshKUWeakCases (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    List (FactSourceCase Sig) :=
  [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] },
   { description := "honest fresh value collapsed out of an earlier-known term",
     ingredientFacts := [.KU (.metaVar ⟨ctxTermCeil ctx⟩)] }]

/-- The two cases, guarded by the literal context guard. -/
def honestFreshKUWeakAlternatives (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ => some (honestFreshKUWeakCases t ctx)

/-- The two cases, guarded by the alias-aware context guard. -/
def honestFreshKUAliasedWeakAlternatives (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match honestFreshSlotAliased? inj t ctx with
  | none => none
  | some _ => some (honestFreshKUWeakCases t ctx)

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
    apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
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
      (tv.set ⟨ctxTermCeil ctx⟩ u) ?_ ?_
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

/-- The derived weak refinement for an atomic `KU` query.  No `FreshSafe` hypothesis. -/
def honestFreshKURefinedWeak (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUWeakAlternatives t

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

/-- **The plug-in weak refinement.**  Matches any `KU` query; declines (falls back to raw
sources) unless the context pins the term to an honest freshness consumption.  Unlike
`honestFreshKUSources` it is available for every carrier, at the price of the second,
open "super" case. -/
def honestFreshKUSourcesWeak (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefinedWeak registry hstd hwf t) }

/-- The certificate of `honestFreshKUSourcesWeak`. -/
theorem honestFreshKUSourcesWeak_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) :
    (honestFreshKUSourcesWeak registry hstd hwf).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefinedWeak_sound registry hstd hwf _)

/-! ## The alias-aware refinement -/

/-- The alias-aware weak refinement for an atomic `KU` query. -/
def honestFreshKUAliasedRefinedWeak (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (_hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedWeakAlternatives inj t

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

/-- **The alias-aware plug-in weak refinement.**  Declines unless the context joins the
term — up to the closure of its term equations — to an honest freshness consumption.
Opt-in like `honestFreshKUAliasedSources`: a source list holds at most one `KU`
catch-all. -/
def honestFreshKUAliasedSourcesWeak (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKUAliasedRefinedWeak registry hstd hwf inj hinj t) }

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

/-- The two chased cases: coerced from `KD t` itself, or collapsed out of an earlier-known
term `u ⊒ t` — recorded as **downward** knowledge `KD ?u` at one fresh metavariable above
the context's ceiling. -/
def honestFreshKUChasedCases (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    List (FactSourceCase Sig) :=
  [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] },
   { description := "honest fresh value collapsed out of an earlier-known term",
     ingredientFacts := [.KD (.metaVar ⟨ctxTermCeil ctx⟩)] }]

/-- The two chased cases, guarded by the literal context guard. -/
def honestFreshKUChasedAlternatives (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ => some (honestFreshKUChasedCases t ctx)

/-- The two chased cases, guarded by the alias-aware context guard. -/
def honestFreshKUAliasedChasedAlternatives (inj : Sig.FunSym → Bool) (t : Sig.GTermPattern)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match honestFreshSlotAliased? inj t ctx with
  | none => none
  | some _ => some (honestFreshKUChasedCases t ctx)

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
    apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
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
      (tv.set ⟨ctxTermCeil ctx⟩ u) ?_ ?_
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

/-- The derived chased refinement for an atomic `KU` query. -/
def honestFreshKURefinedChased (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys)
    (_hwf : registry.frFromFresh) (_hsub : NormFreshSubterm registry.theory.normTerm)
    (t : Sig.GTermPattern) : RefinedSources registry (.KU t) where
  alternatives := honestFreshKUChasedAlternatives t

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

/-- **The plug-in chased refinement.**  Matches any `KU` query; declines (falls back to raw
sources) unless the context pins the term to an honest freshness consumption.  Like
`honestFreshKUSourcesWeak` it is available without `FreshSafe`; unlike it, its second case
is a `KD` fact — the input of the output-anchoring layer — at the price of the carrier's
subterm freshness law. -/
def honestFreshKUSourcesChased (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefinedChased registry hstd hwf hsub t) }

/-- The certificate of `honestFreshKUSourcesChased`. -/
theorem honestFreshKUSourcesChased_sound (registry : GRuleRegistry Sig) {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (hwf : registry.frFromFresh) (hsub : NormFreshSubterm registry.theory.normTerm) :
    (honestFreshKUSourcesChased registry hstd hwf hsub).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKURefinedChased_sound registry hstd hwf hsub _)

/-- The alias-aware chased refinement for an atomic `KU` query. -/
def honestFreshKUAliasedRefinedChased (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys) (_hwf : registry.frFromFresh)
    (_hsub : NormFreshSubterm registry.theory.normTerm) (inj : Sig.FunSym → Bool)
    (_hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedChasedAlternatives inj t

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

/-- **The alias-aware plug-in chased refinement.**  Opt-in like the other `KU` catch-alls:
a source list holds at most one. -/
def honestFreshKUAliasedSourcesChased (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with
        refined := some (honestFreshKUAliasedRefinedChased registry hstd hwf hsub inj hinj t) }

/-- The certificate of `honestFreshKUAliasedSourcesChased`. -/
theorem honestFreshKUAliasedSourcesChased_sound (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hsub : NormFreshSubterm registry.theory.normTerm) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj) :
    (honestFreshKUAliasedSourcesChased registry hstd hwf hsub inj hinj).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined
    (honestFreshKUAliasedRefinedChased_sound registry hstd hwf hsub inj hinj _)

end TamaleanCore.AtomicSources
