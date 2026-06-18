import TamaleanCore.ConsumeBridge
import TamaleanCore.Freshness
import TamaleanCore.Refutation
import TamaleanCore.TraceFormula

/-!
# `checkPlan`: verified, decidable refutation-plan checkers (Phase B core)

This is the verified-*function* counterpart of the `replay` tactic.  Where `replay`
interprets a `Plan` interactively (using the proof context and automation, with no
acceptance guarantee), the functions here decide the **static validity** of a plan
shape as a `Bool` over patterns + registry, and a one-time soundness lemma lifts
`= true` to the property over any valid trace.  The hard, context-and-automation
reasoning lives *once* in the soundness lemma; per-use it is `Bool` evaluation plus
the lemma — the path to a provable acceptance contract (`checkPlan_complete`).

We build it shape-by-shape, factoring out the reusable soundness.  First: the
depth-0 **collision** shape (`consumes` + `consumes` + `freshUnique` + `contra`),
which the recursive `checkPlan` will dispatch to and the tactic can call directly.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-!
## The **structural** checker: recursion on the `Plan` tree

The functions below
**recurse on the `Plan` datatype**, dispatching per node/constructor.  Validity is
tracked by a reified **constraint context** (`Ctx`): each `Reduction` consumes a
context and yields one refined context per case (the `consumes`/`freshUnique`
primitives, reified); each `Closer` decides inconsistency of a context.

A `Constraint` is a *syntactic* token whose meaning (`Constraint.holds`) is the
corresponding `Prop` about the trace, under the framework's two valuations: a
`TermValuation` (`tv`, resolving term metas) and a `TimeValuation` (`iv`, mapping
the plan's abstract step *slots* — `TimeMetaId`s — to concrete trace indices).  A
context is *realised* (`CtxRealized`) when some single pair `(tv, iv)` makes every
constraint hold; the soundness lemma threads that one pair through the reductions,
exactly mirroring how the hand proof reuses `i`/`j` (and the terms) across
`consumes`/`freshUnique`/`contra`.
-/

open TamaleanCore.Refutation in
/-- A reified hypothesis about the trace, parameterised over abstract step *slots*.
A slot is a `TimeMetaId` (the framework's timepoint-variable id), resolved to a
concrete trace index by a `TimeValuation`; the term content is resolved by a
`TermValuation`. -/
inductive Constraint (Sig : GProtocolSignature) where
  /-- `dt.actionAtIdx (A.eval tv) (iv slot)`. -/
  | observed   (A : GActionPattern Sig) (slot : TimeMetaId)
  /-- `Fr (nPat.eval tv) ∈ filterLinear dt[iv slot].premise`. -/
  | frPremise  (nPat : Sig.GTermPattern) (slot : TimeMetaId)
  /-- `iv s = iv t`. -/
  | eqIdx (s t : TimeMetaId)
  /-- `iv s ≠ iv t`. -/
  | neIdx (s t : TimeMetaId)
  deriving DecidableEq

namespace Constraint

variable {Sig : GProtocolSignature}

/-- The `Prop` a constraint denotes, under a `TermValuation` (terms) and a
`TimeValuation` (slots → trace indices) — the framework's two valuations, exactly
the pair `TraceFormula.holds` uses. -/
def holds (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation) :
    Constraint Sig → Prop
  | .observed A slot   => dt.actionAtIdx (A.eval tv) (iv slot)
  | .frPremise n slot  =>
      ∃ h : iv slot < dt.length, GFact.Fr (n.eval tv) ∈ filterLinear (dt[iv slot]'h).premise
  | .eqIdx s t => iv s = iv t
  | .neIdx s t => iv s ≠ iv t

end Constraint

/-- A constraint **context** — the accumulated hypotheses on one plan branch. -/
abbrev Ctx (Sig : GProtocolSignature) := List (Constraint Sig)

/-- A context is **realised** when a *single* pair of valuations satisfies every
constraint in it.  Both are existential: the `TermValuation` resolves term metas
(the property's, *and* the hidden parameters the chase introduces), the
`TimeValuation` resolves slots to trace indices (the property's timepoints *and*
the producing steps' indices).  Sharing one pair across the context is what lets a
`freshUnique` over slots `s`/`t` conclude `iv s = iv t` against an `neIdx s t`
seeded earlier — and, for the producer chase, lets a surfaced fact match the
negated goal under the same `tv`. -/
def CtxRealized (dt : GDetailedTrace Sig) (ctx : Ctx Sig) : Prop :=
  ∃ (tv : Sig.TermValuation) (iv : TimeValuation), ∀ c ∈ ctx, c.holds dt tv iv

open TamaleanCore.Refutation

/-- Reify one **reduction** step: from the current context produce one refined
context per case, or `none` (rejecting — sound, as rejection carries no obligation).
Mirrors the verified primitives:
* `consumes A (.Fr nPat) off`: needs an `observed A slot` already in `ctx` (reusing
  its slot) plus the static side-conditions of `actionConsumesFactU_sound`; adds
  `frPremise nPat slot`.
* `freshUnique nPat`: needs two distinct slots with `frPremise nPat ·`; adds their
  `eqIdx` (`fresh_consumed_unique`).
* `producer`/`actionOrigin`: rejected for now. -/
def checkReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Ctx Sig))
  | .consumes A (.Fr nPat) off =>
      -- find an `observed A slot` in `ctx`, reuse its slot
      match (ctx.filterMap fun c => match c with
              | .observed A' slot => if A' = A then some slot else none
              | _ => none).head? with
      | none => none
      | some slot =>
        if decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckU registry A (.Fr nPat) off then
          some [Constraint.frPremise nPat slot :: ctx]
        else none
  | .consumes _ _ _ => none
  | .freshUnique nPat =>
      if registry.frFromFreshB then
        match (ctx.filterMap fun c => match c with
                | .frPremise n' slot => if n' = nPat then some slot else none
                | _ => none) with
        | s :: rest =>
          match (rest.filter (· ≠ s)).head? with
          | none => none
          | some t => some [Constraint.eqIdx s t :: ctx]
        | [] => none
      else none
  | .producer _ => none
  | .actionOrigin _ => none

/-- Reify the **closer**: `contra` succeeds iff the context holds both `eqIdx s t`
and a contradicting `neIdx` (in either order). -/
def checkCloser (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      ctx.any fun c => match c with
        | .eqIdx s t =>
            ctx.contains (Constraint.neIdx s t) || ctx.contains (Constraint.neIdx t s)
        | _ => false

/-!
The **structural** plan checker recurses on the `Plan` tree, dispatching per
constructor.  At a `reduce` node it runs `checkReduction` then recurses on the
sub-plans against the produced contexts (one per case, via the mutually-recursive
`checkPlanList`); at a `close` leaf it runs `checkCloser`.  The nested recursion
through `cases : List (Plan Sig)` is made structural by the companion list
function, which recurses on `cases` directly (so each sub-`plan` is a subterm).
-/
mutual
/-- The structural plan checker (see the note above). -/
def checkPlan (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close c => checkCloser ctx c
  | .reduce r cases =>
      match checkReduction registry ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanList registry ctxs cases
/-- Companion of `checkPlan`: zip the per-case contexts `ctxs` against the
sub-plans `cases` (recursing structurally on `cases`) and check each pair. -/
def checkPlanList (registry : GRuleRegistry Sig) :
    List (Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ctx :: ctxs, plan :: plans =>
      checkPlan registry ctx plan && checkPlanList registry ctxs plans
end

/-- **Reduction soundness (the per-node obligation transfer).**  If `checkReduction`
accepts a reduction in a *realised* context, then **at least one** produced
case-context is again realised — the branch matching the step that actually fired
(for a branching reduction only that branch is realised; for the non-branching
`consumes`/`freshUnique` it is the single produced context).  Stated as `∃` (not
`∀`) so it is sound for branching reductions too; the realised branch's
realisation extends the original with what the verified primitive supplies.  This
is the heart of the structural soundness. -/
theorem checkReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry ctx r = some ctxs)
    (hreal : CtxRealized dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  cases r with
  | producer F => simp [checkReduction] at hred
  | actionOrigin A => simp [checkReduction] at hred
  | consumes A L off =>
    -- only `L = .Fr nPat` is accepted
    cases L with
    | In _ => simp [checkReduction] at hred
    | Out _ => simp [checkReduction] at hred
    | KD _ => simp [checkReduction] at hred
    | KU _ => simp [checkReduction] at hred
    | ProtoFact _ _ => simp [checkReduction] at hred
    | Fr nPat =>
      -- recover the chosen slot and the side conditions
      simp only [checkReduction] at hred
      -- the matched slot comes from a `filterMap … |>.head?`
      set slots := (ctx.filterMap fun c => match c with
        | .observed A' slot => if A' = A then some slot else none
        | _ => none) with hslots
      cases hhd : slots.head? with
      | none => rw [hhd] at hred; simp at hred
      | some slot =>
        rw [hhd] at hred
        by_cases hcond : (decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckU registry A (.Fr nPat) off) = true
        · simp only [if_pos hcond, Option.some.injEq] at hred
          -- ctxs = [frPremise nPat slot :: ctx]
          subst hred
          -- extract the conditions
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨⟨hoff, hfrm⟩, hlin⟩, hchk⟩ := hcond
          -- the slot picked is from an `observed A slot ∈ ctx`
          have hslotmem : slot ∈ slots := List.mem_of_mem_head? hhd
          rw [hslots, List.mem_filterMap] at hslotmem
          obtain ⟨c0, hc0mem, hc0eq⟩ := hslotmem
          -- decode: `c0 = observed A slot`
          have hc0 : c0 = Constraint.observed A slot := by
            cases c0 with
            | observed A' s' =>
              by_cases hA : A' = A
              · subst hA
                simp only [if_true, Option.some.injEq] at hc0eq
                subst hc0eq; rfl
              · simp only [if_neg hA] at hc0eq; exact absurd hc0eq (by simp)
            | frPremise _ _ => simp at hc0eq
            | eqIdx _ _ => simp at hc0eq
            | neIdx _ _ => simp at hc0eq
          subst hc0
          -- the realised observation at slot
          have hobs : dt.actionAtIdx (A.eval tv) (iv slot) :=
            henv _ hc0mem
          -- apply the verified consume primitive
          have hc := actionConsumesFactU_sound registry hoff hlin hchk htr tv hobs
          rw [GFactPattern.eval_freshVal hfrm] at hc
          simp only [GFactPattern.eval] at hc
          -- hc : GFact.Fr (nPat.eval tv) ∈ filterLinear dt[iv slot].premise
          -- the single produced branch is the realised one
          refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
          intro c hc'
          rcases List.mem_cons.mp hc' with h | h
          · subst h
            exact ⟨hobs.1, hc⟩
          · exact henv c h
        · simp only [if_neg hcond] at hred; exact absurd hred (by simp)
  | freshUnique nPat =>
    simp only [checkReduction] at hred
    by_cases hwfB : registry.frFromFreshB = true
    · rw [if_pos hwfB] at hred
      -- the slots with `frPremise nPat ·`
      have hfslots : ∀ u, u ∈ (ctx.filterMap fun c => match c with
          | .frPremise n' slot => if n' = nPat then some slot else none
          | _ => none) → Constraint.frPremise nPat u ∈ ctx := by
        intro u hu
        rw [List.mem_filterMap] at hu
        obtain ⟨c0, hc0mem, hc0eq⟩ := hu
        cases c0 with
        | observed _ _ => simp at hc0eq
        | frPremise n' s' =>
          by_cases hn : n' = nPat
          · subst hn; simp only [if_true, Option.some.injEq] at hc0eq
            subst hc0eq; exact hc0mem
          · simp only [if_neg hn] at hc0eq; exact absurd hc0eq (by simp)
        | eqIdx _ _ => simp at hc0eq
        | neIdx _ _ => simp at hc0eq
      -- decode the two chosen slots
      generalize hfs : (ctx.filterMap fun c => match c with
          | .frPremise n' slot => if n' = nPat then some slot else none
          | _ => none) = fl at hred ⊢
      match fl, hfs, hred with
      | [], _, hred => exact absurd hred (by simp)
      | s :: rest, hfs, hred =>
        simp only at hred
        cases hht : (rest.filter (· ≠ s)).head? with
        | none => rw [hht] at hred; exact absurd hred (by simp)
        | some t =>
          rw [hht] at hred
          simp only [Option.some.injEq] at hred
          subst hred
          -- `s ∈ fslots` and `t ∈ fslots`
          have hsmem : Constraint.frPremise nPat s ∈ ctx :=
            hfslots s (by rw [hfs]; exact List.mem_cons_self)
          have htin : t ∈ rest.filter (· ≠ s) := List.mem_of_mem_head? hht
          have htmem : Constraint.frPremise nPat t ∈ ctx :=
            hfslots t (by rw [hfs]; exact List.mem_cons_of_mem _ (List.mem_of_mem_filter htin))
          -- both consume the same `Fr`, so the steps coincide
          obtain ⟨hsl, hsmem'⟩ := henv _ hsmem
          obtain ⟨htl, htmem'⟩ := henv _ htmem
          have hwf := registry.frFromFresh_of_B hwfB
          have heq : iv s = iv t :=
            fresh_consumed_unique hwf htr hfu hsl htl hsmem' htmem'
          -- the single produced branch is the realised one
          refine ⟨_, List.mem_singleton.mpr rfl, tv, iv, ?_⟩
          intro c hc'
          rcases List.mem_cons.mp hc' with h | h
          · subst h; exact heq
          · exact henv c h
    · simp only [Bool.not_eq_true] at hwfB
      rw [if_neg (by simp [hwfB])] at hred; simp at hred

mutual
/-- **The structural checker is sound.**  Proved by induction on the `Plan` (mutually
with `checkPlanList_sound`), mirroring `checkPlan`'s recursion: if `checkPlan` accepts
a plan in a *realised* context, that context is inconsistent (`False`).
* `close contra`: `checkCloser` exhibits `eqIdx s t` and `neIdx s t` in `ctx`; their
  realisations `iv s = iv t` and `iv s ≠ iv t` clash.
* `reduce r cases`: `checkReduction` produces *some* realised case-context
  (`checkReduction_sound`, `∃`), and since `checkPlanList` accepted every case, the
  IH (`checkPlanList_sound`) closes that realised one. -/
theorem checkPlan_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig),
      checkPlan registry ctx plan = true → CtxRealized dt ctx → False
  | .close c, ctx, hchk, hreal => by
    cases c with
    | contra =>
      obtain ⟨tv, iv, henv⟩ := hreal
      -- `checkCloser ctx contra = true` ⟹ some `eqIdx s t` with a contradicting `neIdx`
      simp only [checkPlan, checkCloser, List.any_eq_true] at hchk
      obtain ⟨c0, hc0mem, hc0⟩ := hchk
      cases c0 with
      | observed _ _ => simp at hc0
      | frPremise _ _ => simp at hc0
      | neIdx _ _ => simp at hc0
      | eqIdx s t =>
        simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc0
        have heq : iv s = iv t := henv _ hc0mem
        rcases hc0 with hne | hne
        · exact (henv _ hne) heq
        · exact (henv _ hne) heq.symm
  | .reduce r cases, ctx, hchk, hreal => by
    -- `checkPlan (reduce r cases) = true` ⟹ `checkReduction = some ctxs`, lengths match,
    -- and `checkPlanList ctxs cases` (every case accepted).
    simp only [checkPlan] at hchk
    cases hred : checkReduction registry ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hlen, hlist⟩ := hchk
      -- the actual firing branch is realised (∃, not ∀ — sound for branching too)
      exact checkPlanList_sound registry htr hfu ctxs cases hlist hlen
        (checkReduction_sound registry htr hfu ctx r ctxs hred hreal)
/-- Companion induction for `checkPlan_sound`: `checkPlanList` accepts *every*
`(ctx, plan)` pair, and *some* context is realised (`∃` — for a branching reduction,
the branch of the rule that actually fired); the realised context's paired plan is
accepted, so `checkPlan_sound` on it derives `False`.  Recurses structurally through
the lists to locate the realised branch; the length match keeps `ctxs`/`cases`
aligned so the realised context always has a paired plan. -/
theorem checkPlanList_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      checkPlanList registry ctxs cases = true →
      ctxs.length = cases.length →
      (∃ ctx' ∈ ctxs, CtxRealized dt ctx') → False
  | ctx :: rest, plan :: plans, hchk, hlen, hex => by
    simp only [checkPlanList, Bool.and_eq_true] at hchk
    obtain ⟨ctx', hmem, hreal'⟩ := hex
    rcases List.mem_cons.mp hmem with h | h
    · exact checkPlan_sound registry htr hfu plan ctx hchk.1 (h ▸ hreal')
    · exact checkPlanList_sound registry htr hfu rest plans hchk.2
        (by simpa using hlen) ⟨ctx', h, hreal'⟩
  | [], [], _, _, hex => by obtain ⟨_, hmem, _⟩ := hex; exact absurd hmem (by simp)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
end

end TamaleanCore.Refutation.Checker
