import TamaleanCore.Normalized.Freshness

/-!
# Fact positions that always hold a fresh name

Tamarin knows from sorts that `~x` is a fresh name, and from the rules which state-fact
positions carry one: `!Psk($A, $B, ~psk)` is concluded only by a rule that took `~psk` from
`Fr(~psk)`, so every rule reading `!Psk(A, B, psk)` holds a fresh name in `psk`, sort or no
sort.  This file computes that information from a registry and proves it once.

A **position** `(F, i)` is argument `i` of the protocol fact `F`.  A set `S` of positions is
**closed** (`Closed`) when every rule, at every position of `S` of every protocol fact it
concludes, puts a variable it binds to a fresh name (`freshVar`):

* a variable the rule side-conditions `isFresh` (Tamarin's `~x`), or
* a variable it reads from a premise `Fr(x)`, or from a position of `S` of a protocol-fact
  premise.

`invariant` shows, by strong induction on the trace, that in every reachable state every
position of a closed set holds a fresh name, and `freshVar_sound` that a variable a rule binds
fresh evaluates, normalized, to a fresh name in every step of the rule.  Soundness asks nothing
of `S` but closedness, which is decidable; the rules are all the registry's, the attacker's
included (they conclude no protocol fact, so they never falsify it).

`freshPositions` computes the largest closed set, the greatest fixpoint of `prune` below every
position some rule concludes, and `closed_freshPositions` proves it closed for every rule list,
so a model needs no check of its own.
-/

namespace TamaleanCore.FreshPositions

open TamaleanCore

variable {Sig : GProtocolSignature}

/-- A set of protocol-fact argument positions: `(F, i)` is argument `i` of the fact `F`. -/
abbrev PosSet (Sig : GProtocolSignature) := List (Sig.FactSym × Nat)

/-- Membership in a position set, as a `Bool`. -/
def PosSet.has (S : PosSet Sig) (s : Sig.FactSym) (j : Nat) : Bool :=
  S.any fun e => decide (e = (s, j))

theorem PosSet.has_iff {S : PosSet Sig} {s : Sig.FactSym} {j : Nat} :
    S.has s j = true ↔ (s, j) ∈ S := by
  simp [PosSet.has]

/-! ## Closed position sets -/

/-- A premise binds `x` to a fresh name under `S`: it is `Fr(x)`, or a protocol fact with `x`
at one of its positions in `S`. -/
def premiseFresh (S : PosSet Sig) (x : TermMetaId) : GFactPattern Sig → Bool
  | .Fr (.metaVar y) => decide (y = x)
  | .ProtoFact s args => args.zipIdx.any fun e => decide (e.1 = .metaVar x) && S.has s e.2
  | _ => false

/-- The rule binds the metavariable `x` to a fresh name under `S`: an `isFresh` side
condition, or a premise (`premiseFresh`). -/
def freshVar (S : PosSet Sig) (R : GProtocolRule Sig) (x : TermMetaId) : Bool :=
  decide (GTermCondition.isFresh (.metaVar x) ∈ R.sideConditions)
    || R.premises.any (premiseFresh S x)

/-- A conclusion argument is fresh under `S`: a metavariable the rule binds fresh. -/
def freshArg (S : PosSet Sig) (R : GProtocolRule Sig) : Sig.GTermPattern → Bool
  | .metaVar x => freshVar S R x
  | _ => false

/-- **`S` is closed under the rules**: every rule puts, at every position of `S` of every
protocol fact it concludes, a variable it binds to a fresh name. -/
def Closed (rules : List (GLawfulProtocolRule Sig)) (S : PosSet Sig) : Bool :=
  rules.all fun lr => lr.rule.conclusions.all fun
    | .ProtoFact s args => args.zipIdx.all fun e => !S.has s e.2 || freshArg S lr.rule e.1
    | _ => true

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
        | concrete _ => simp [premiseFresh] at hFx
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
      | concrete _ => simp [freshArg] at hqc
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

/-- Add a position unless it is already there. -/
def PosSet.insert (S : PosSet Sig) (s : Sig.FactSym) (j : Nat) : PosSet Sig :=
  if S.has s j then S else S ++ [(s, j)]

/-- Every position of every protocol fact the rules conclude, in the order the rules first
conclude them. -/
def allPositions (rules : List (GLawfulProtocolRule Sig)) : PosSet Sig :=
  rules.foldl (init := []) fun acc lr => lr.rule.conclusions.foldl (init := acc) fun acc' F =>
    match F with
    | .ProtoFact s args => (List.range args.length).foldl (init := acc') fun a j => a.insert s j
    | _ => acc'

/-- A position survives a round when every rule concluding its fact puts there a variable it
binds fresh under `S` (a conclusion too short to have the position says nothing). -/
def keep (rules : List (GLawfulProtocolRule Sig)) (S : PosSet Sig)
    (e : Sig.FactSym × Nat) : Bool :=
  rules.all fun lr => lr.rule.conclusions.all fun
    | .ProtoFact s args =>
        !decide (s = e.1) || (match args[e.2]? with
          | some q => freshArg S lr.rule q
          | none => true)
    | _ => true

/-- One round of pruning. -/
def prune (rules : List (GLawfulProtocolRule Sig)) (S : PosSet Sig) : PosSet Sig :=
  S.filter (keep rules S)

/-- Prune until a round removes nothing, for at most `n` rounds. -/
def gfp (rules : List (GLawfulProtocolRule Sig)) : Nat → PosSet Sig → PosSet Sig
  | 0, S => S
  | n + 1, S =>
      if (prune rules S).length = S.length then S else gfp rules n (prune rules S)

/-- **The fresh positions of a rule list**: the largest closed set of concluded positions.
Every round but the last removes a position, so one round more than there are positions
suffices. -/
def freshPositions (rules : List (GLawfulProtocolRule Sig)) : PosSet Sig :=
  gfp rules ((allPositions rules).length + 1) (allPositions rules)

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

end TamaleanCore.FreshPositions
