import TamaleanCore.DerivedSources
import TamaleanCore.Freshness
import TamaleanCore.Deduction

/-!
# Derived sources for **atomic** attacker facts

`DerivedSources` handles compound attacker facts; `Anchoring` handles the `KD` side of
self-anchored ones.  Both stop at an atomic term, because for a bare nonce the producers `pub`
and `gen_fresh` are genuine and cannot be excluded structurally.  This file closes the `KU`
half of that gap **generically**, so a protocol no longer writes its own honest-freshness
refinement.

## What replaces the missing sort

Tamarin states this source over a *fresh-sorted* query, `!KU(~t)`, and lists three cases —
`Coerce`, the protocol rule that emitted the nonce, and its own `fresh` rule.  We have no sorts,
so the fresh-sortedness has to come from the constraint context: `honestFreshSlot?` looks for a
slot that consumes `Fr t` under a rule the context records as *not* `gen_fresh`.

That guard buys more than sortedness — it also discharges Tamarin's third case up front. A
freshness resource is consumed once (`fresh_consumed_unique`), so if the context pins its
consumption to an honest rule, `gen_fresh` cannot have consumed it too, and the attacker cannot
have generated `t` himself.  `pub` goes by freshness, `kuApply` because a fresh atom is not a
function application.  One case survives: the coercion from `KD`.

Nothing here mentions a protocol.  The rule the context pins may be *any* registry rule other
than the attacker's generator.
-/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-! ## The context guard -/

/-- Is this the attacker's own freshness generator?  Compared by rule **name**, which is sound
in the direction used below: different names imply different rules. -/
def isGenFreshRule (R : GLawfulProtocolRule Sig) : Bool :=
  decide (R.rule.name = (AttackerRules.genFresh Sig).rule.name)

theorem ne_genFresh_of_isGenFreshRule_false {R : GLawfulProtocolRule Sig}
    (h : isGenFreshRule R = false) : R ≠ AttackerRules.genFresh Sig := by
  intro heq
  rw [isGenFreshRule, heq] at h
  simp at h

/-- A context slot that consumes `Fr t` under a rule the context records, and that rule is not
`gen_fresh`.  This is the framework's stand-in for Tamarin's `~`-sorted query variable. -/
def honestFreshSlot? (t : Sig.GTermPattern) (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .frPremise t' slot =>
        if t' = t && ctx.any (fun c' => match c' with
            | .ruleAt R slot' => decide (slot' = slot) && !isGenFreshRule R
            | _ => false) then
          some slot
        else none
    | _ => none).head?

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
        | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ =>
            simp at hc'eq
      next _ => simp at heq
  | formula _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _ => simp at heq

/-- The guard really does witness an honest freshness use. -/
theorem honestFreshUse_of_slot {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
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
theorem honestFresh_KU_source_KD {registry : GRuleRegistry Sig} (hstd : registry.Standard)
    (hwf : registry.frFromFresh) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {t : Sig.GTerm} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state) :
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
  · exact (AttackerRules.kuApply_not_producer hp hku hconcl hfresh).elim

/-- The single surviving case, guarded by the context. -/
def honestFreshKUAlternatives (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (FactSourceCase Sig)) :=
  match honestFreshSlot? t ctx with
  | none => none
  | some _ =>
      some [{ description := "honest fresh value learned via KD", ingredientFacts := [.KD t] }]

/-- The derived refinement for an atomic `KU` query. -/
def honestFreshKURefined (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    simp only [honestFreshKUAlternatives] at hcases
    cases hslot : honestFreshSlot? t ctx with
    | none => rw [hslot] at hcases; simp at hcases
    | some freshSlot =>
        rw [hslot] at hcases
        simp only [Option.some.injEq] at hcases
        subst cases
        obtain ⟨tv, iv, henv⟩ := hreal
        obtain ⟨state, hpre, hKU⟩ := henv _ hknow
        have huse := honestFreshUse_of_slot henv hslot
        have hKU' : GFact.KU (registry.theory.normTerm (t.eval tv)) ∈ state := by
          simpa [GFactPattern.evalT, registry.theory.normFact_eq,
            GFactPattern.eval, GFact.mapTerms] using hKU
        have hKD := honestFresh_KU_source_KD hstd hwf htr hfu hpre huse hKU'
        refine ⟨{ description := "honest fresh value learned via KD",
                  ingredientFacts := [.KD t] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv
          (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas]))
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        simpa [GFactPattern.evalT, registry.theory.normFact_eq,
          GFactPattern.eval, GFact.mapTerms] using hKD

/-- **The plug-in refinement.**  Matches any `KU` query; declines (falls back to raw sources)
unless the context pins the term to an honest freshness consumption. -/
def honestFreshKUSources (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (hwf : registry.frFromFresh) : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined registry hstd hwf t) }

end TamaleanCore.AtomicSources
