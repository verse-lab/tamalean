import Tamalean.Engine.Normalized.FreshPositions
import Tamalean.Core.Normalized.FreshnessSound

/-!
# Fact positions that always hold a fresh name: the proofs

The fresh-position invariant: on every valid trace, a position the computed set names holds a fresh
name in every fact of a reachable state.  The code they are about is in `FreshPositions.lean`.
-/

namespace Tamalean.Core.FreshPositions

open Tamalean.Core

variable {Sig : GProtocolSignature}

theorem PosSet.has_iff {S : PosSet Sig} {s : Sig.FactSym} {j : Nat} :
    S.has s j = true ↔ (s, j) ∈ S := by
  simp [PosSet.has]

/-! ## The invariant -/

/-- What `S` says of one ground fact: its arguments at positions of `S` are fresh names. -/
def FreshAt (S : PosSet Sig) : GFact Sig → Prop
  | .ProtoFact s args => ∀ j a, args[j]? = some a → S.has s j = true → a.IsFresh
  | _ => True

private theorem evalT_Fr (T : GTheory Sig) (ρ : Sig.TermValuation) (p : Sig.GTermPattern) :
    (GFactPattern.Fr p).evalT T ρ = GFact.Fr (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms]

private theorem evalT_ProtoFact (T : GTheory Sig) (ρ : Sig.TermValuation) (s : Sig.FactSym)
    (ps : List Sig.GTermPattern) :
    (GFactPattern.ProtoFact s ps).evalT T ρ =
      GFact.ProtoFact s (ps.map fun p => T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFactPattern.eval, GFact.mapTerms,
    Function.comp_def]

/-- **A variable a rule binds fresh holds a fresh name.**  In a step whose side conditions
hold, whose premises satisfy the invariant and whose `Fr` premises are fresh, a metavariable
`freshVar` flags evaluates, normalized, to a fresh name. -/
theorem freshVar_eval (step : GStep Sig) {S : PosSet Sig} {x : TermMetaId}
    (hside : step.sideConditionsHold)
    (hprem : ∀ f ∈ step.premise, FreshAt S f)
    (hfr : ∀ t, GFact.Fr t ∈ step.premise → t.IsFresh)
    (h : freshVar S step.lawfulRule.rule x = true) :
    (step.theory.normTerm (step.valuation x)).IsFresh := by
  rw [freshVar, Bool.or_eq_true] at h
  rcases h with hsc | hp
  · have := hside _ (of_decide_eq_true hsc)
    simpa [GTermCondition.evalT, GTermPattern.eval] using this
  · obtain ⟨F, hF, hFx⟩ := List.any_eq_true.mp hp
    have hmem : F.evalT step.theory step.valuation ∈ step.premise :=
      GStep.mem_premise.mpr ⟨F, hF, rfl⟩
    cases F with
    | Fr p =>
        cases p with
        | metaVar y =>
            simp only [premiseFresh, decide_eq_true_eq] at hFx
            subst hFx
            rw [evalT_Fr] at hmem
            simpa [GTermPattern.eval] using hfr _ hmem
        | fresh _ | const _ => simp [premiseFresh] at hFx
        | func _ _ => simp [premiseFresh] at hFx
    | ProtoFact s args =>
        simp only [premiseFresh, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hFx
        obtain ⟨⟨q, j⟩, hqj, hq, hS⟩ := hFx
        simp only at hq hS
        subst hq
        rw [evalT_ProtoFact] at hmem
        have hinv := hprem _ hmem
        simp only [FreshAt] at hinv
        refine hinv j _ ?_ hS
        rw [List.getElem?_map, List.mem_zipIdx_iff_getElem?.mp hqj]
        simp [GTermPattern.eval]
    | In _ | Out _ | KD _ | KU _ => simp [premiseFresh] at hFx

/-- One step of a closed set's rules preserves the invariant. -/
theorem step_freshAt {rules : List (GLawfulProtocolRule Sig)} {S : PosSet Sig}
    (hS : Closed rules S = true) (step : GStep Sig) (hrule : step.lawfulRule ∈ rules)
    (hside : step.sideConditionsHold)
    (hprem : ∀ f ∈ step.premise, FreshAt S f)
    (hfr : ∀ t, GFact.Fr t ∈ step.premise → t.IsFresh) :
    ∀ f ∈ step.conclusion, FreshAt S f := by
  intro f hf
  obtain ⟨F, hF, rfl⟩ := GStep.mem_conclusion.mp hf
  have hc := List.all_eq_true.mp (List.all_eq_true.mp hS _ hrule) F hF
  cases F with
  | ProtoFact s args =>
      rw [evalT_ProtoFact]
      intro j a ha hj
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      have hqc := List.all_eq_true.mp hc (q, j) (List.mem_zipIdx_iff_getElem?.mpr hq)
      simp only [hj, Bool.not_true, Bool.false_or] at hqc
      cases q with
      | metaVar x =>
          simpa [GTermPattern.eval] using freshVar_eval step hside hprem hfr hqc
      | fresh _ | const _ => simp [freshArg] at hqc
      | func _ _ => simp [freshArg] at hqc
  | In _ | Out _ | Fr _ | KD _ | KU _ =>
      simp [GFactPattern.evalT, GTheory.normFact_eq, GFactPattern.eval, GFact.mapTerms, FreshAt]

/-- **The fresh-position invariant.**  For a position set closed under the registry's rules,
on a registry whose `Fr` conclusions have fresh payloads (`freshPayloadCheck`), every fact of
every reachable state holds a fresh name at each of its positions in the set. -/
theorem invariant (registry : GRuleRegistry Sig) (hpayload : registry.freshPayloadCheck = true)
    {S : PosSet Sig} (hS : Closed registry.rules S = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {state : GState Sig}, GSteps registry initialState (dt.take i) state →
      ∀ f ∈ state, FreshAt S f := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro state hpre f hf
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hp
  exact step_freshAt hS (dt[p]'hp) hrule hside
    (fun g hg => ih p hpi hpre0 g (htrans.premise_avail g hg))
    (fun t ht => reachable_Fr_isFresh registry hpayload hpre0 (htrans.premise_avail _ ht))
    f hconcl

/-- **A variable a rule binds fresh holds a fresh name, in every step of a valid trace**: the
invariant, read at the step's premises. -/
theorem freshVar_sound (registry : GRuleRegistry Sig)
    (hpayload : registry.freshPayloadCheck = true)
    {S : PosSet Sig} (hS : Closed registry.rules S = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {p : Nat} (hp : p < dt.length) {x : TermMetaId}
    (hx : freshVar S (dt[p]'hp).lawfulRule.rule x = true) :
    (registry.theory.normTerm ((dt[p]'hp).valuation x)).IsFresh := by
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨s0, _s1, hpre0, htrans⟩ := hsteps.decompose hp
  rw [← htrans.theory_eq]
  exact freshVar_eval (dt[p]'hp) htrans.side
    (fun g hg => invariant registry hpayload hS htr p hpre0 g (htrans.premise_avail g hg))
    (fun t ht => reachable_Fr_isFresh registry hpayload hpre0 (htrans.premise_avail _ ht)) hx

/-! ## The largest closed set

Positions are pruned from the set of every position some rule concludes until none is left
to prune.  The result is closed for every rule list (`closed_freshPositions`). -/

/-- A set every position of which survives a round is closed. -/
theorem closed_of_keep {rules : List (GLawfulProtocolRule Sig)} {S : PosSet Sig}
    (h : ∀ e ∈ S, keep rules S e = true) : Closed rules S = true := by
  rw [Closed, List.all_eq_true]
  intro lr hlr
  rw [List.all_eq_true]
  intro F hF
  cases F with
  | ProtoFact s args =>
      rw [List.all_eq_true]
      intro e he
      rcases hs : S.has s e.2 with _ | _
      · rfl
      · have hk := h (s, e.2) (PosSet.has_iff.mp hs)
        have hk' := List.all_eq_true.mp (List.all_eq_true.mp hk lr hlr) _ hF
        simp only [decide_true, Bool.not_true, Bool.false_or] at hk'
        rw [List.mem_zipIdx_iff_getElem?.mp he] at hk'
        simpa using hk'
  | In _ | Out _ | Fr _ | KD _ | KU _ => rfl

/-- A round that removes nothing leaves a set every position of which survives. -/
theorem keep_of_prune_length {rules : List (GLawfulProtocolRule Sig)} {S : PosSet Sig}
    (h : (prune rules S).length = S.length) : ∀ e ∈ S, keep rules S e = true := by
  have hfix : prune rules S = S := by
    rw [prune] at h ⊢
    exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp h)
  intro e he
  rw [← hfix] at he
  exact (List.mem_filter.mp he).2

theorem gfp_keep (rules : List (GLawfulProtocolRule Sig)) :
    ∀ (n : Nat) (S : PosSet Sig), S.length < n →
      ∀ e ∈ gfp rules n S, keep rules (gfp rules n S) e = true := by
  intro n
  induction n with
  | zero => intro S h; omega
  | succ n ih =>
      intro S hlen
      rw [gfp]
      split
      · rename_i heq
        exact keep_of_prune_length heq
      · rename_i hne
        refine ih _ ?_
        have hle : (prune rules S).length ≤ S.length := List.length_filter_le _ _
        omega

/-- **The computed set is closed**, for every rule list: no model has to check it. -/
theorem closed_freshPositions (rules : List (GLawfulProtocolRule Sig)) :
    Closed rules (freshPositions rules) = true :=
  closed_of_keep (gfp_keep rules _ _ (Nat.lt_succ_self _))

end Tamalean.Core.FreshPositions
