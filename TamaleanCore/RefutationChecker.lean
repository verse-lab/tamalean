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
  /-- An arbitrary reified trace proposition.  This is the general logical
  layer used for negated consequents; protocol reductions may coexist with it. -/
  | formula (phi : NNFFormula Sig)
  /-- `Fr (nPat.eval tv) ∈ filterLinear dt[iv slot].premise`. -/
  | frPremise  (nPat : Sig.GTermPattern) (slot : TimeMetaId)
  /-- The fact `F.eval tv` was available in the state reached by the first
  `iv slot` steps (`∃ s, GSteps registry initialState (dt.take (iv slot)) s ∧
  F.eval tv ∈ s`).  Surfaced by `actionOrigin` (the emitter's premises were
  available beforehand) and consumed by `producer`. -/
  | factInState (F : GFactPattern Sig) (slot : TimeMetaId)
  deriving DecidableEq

namespace Constraint

variable {Sig : GProtocolSignature}

/-- Smart constructors for the common trace-level constraints.  They are
abbreviations only: all four share the single `formula` representation. -/
def observed (A : GActionPattern Sig) (slot : TimeMetaId) : Constraint Sig :=
  .formula (.atom true (.action A slot))

def noAction (A : GActionPattern Sig) : Constraint Sig :=
  let bound : TimeMetaId := ⟨0⟩
  .formula (.allT bound (.atom false (.action A bound)))

def eqIdx (s t : TimeMetaId) : Constraint Sig :=
  if s.val ≤ t.val then .formula (.atom true (.tEq s t))
  else .formula (.atom true (.tEq t s))

def neIdx (s t : TimeMetaId) : Constraint Sig :=
  if s.val ≤ t.val then .formula (.atom false (.tEq s t))
  else .formula (.atom false (.tEq t s))

/-- The `Prop` a constraint denotes, under a `TermValuation` (terms) and a
`TimeValuation` (slots → trace indices) — the framework's two valuations, exactly
the pair `TraceFormula.holds` uses.  `factInState` additionally needs the
`registry` (it speaks of a `GSteps` run), so it is threaded in. -/
def holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    Constraint Sig → Prop
  | .formula phi => phi.eval dt tv iv
  | .frPremise n slot  =>
      ∃ h : iv slot < dt.length, GFact.Fr (n.eval tv) ∈ filterLinear (dt[iv slot]'h).premise
  | .factInState F slot =>
      ∃ s, GSteps registry initialState (dt.take (iv slot)) s ∧ F.eval tv ∈ s

/-- The term meta variables a constraint mentions (slots are *time* metas, a
disjoint namespace, so they are not collected here). -/
def termMetas : Constraint Sig → List TermMetaId
  | .formula phi => phi.termMetas
  | .frPremise n _ => n.metas
  | .factInState F _ => F.metas

/-- The *time* meta variables a constraint mentions. -/
def timeMetas : Constraint Sig → List TimeMetaId
  | .formula phi => phi.timeMetas
  | .frPremise _ s | .factInState _ s => [s]

/-- A constraint's meaning depends on the time valuation only at its slots: two
time valuations agreeing on `c.timeMetas` make `c` hold equivalently.  Lets a freshly
*set* slot `p` (above every existing slot) leave all existing constraints intact. -/
theorem holds_congr_iv (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation} (c : Constraint Sig)
    (h : ∀ s ∈ c.timeMetas, iv₁ s = iv₂ s) :
    c.holds registry dt tv iv₁ ↔ c.holds registry dt tv iv₂ := by
  cases c with
  | formula phi => exact phi.eval_congr_iv dt tv h
  | frPremise n slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | factInState F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]

/-- A constraint's meaning depends only on the valuation's values at its term
metas: two valuations agreeing on `c.termMetas` make `c` hold equivalently.  Hence a
constraint whose metas all lie below a fresh `off` is invariant under
`freshVal off · ·` (which only differs from `qv` at/above `off`). -/
theorem holds_congr (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation} (c : Constraint Sig)
    (h : ∀ id ∈ c.termMetas, tv₁ id = tv₂ id) :
    c.holds registry dt tv₁ iv ↔ c.holds registry dt tv₂ iv := by
  cases c with
  | formula phi => exact phi.eval_congr_tv dt iv h
  | frPremise n slot => simp only [holds]; rw [GTermPattern.eval_congr n h]
  | factInState F slot => simp only [holds]; rw [GFactPattern.eval_congr F h]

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
def CtxRealized (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (ctx : Ctx Sig) : Prop :=
  ∃ (tv : Sig.TermValuation) (iv : TimeValuation), ∀ c ∈ ctx, c.holds registry dt tv iv

open TamaleanCore.Refutation

/-- One past the largest slot value used anywhere in `ctx` (`0` if none) — a slot
that is provably distinct from every slot already in scope, used by `producer` to
name the (existentially-chosen) producing step. -/
def ctxSlotCeil (ctx : Ctx Sig) : Nat :=
  (ctx.flatMap (fun c => c.timeMetas.map TimeMetaId.val)).foldr (fun v acc => max (v + 1) acc) 0

theorem foldr_max_gt {l : List Nat} {v : Nat} (h : v ∈ l) :
    v < l.foldr (fun v acc => max (v + 1) acc) 0 := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih h') (Nat.le_max_right _ _)

theorem slot_lt_ctxSlotCeil {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {s : TimeMetaId} (hs : s ∈ c.timeMetas) : s.val < ctxSlotCeil ctx :=
  foldr_max_gt (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)

/-- One past the largest *term* meta used anywhere in `ctx`.  An offset chosen
above this (and above the query's metas) is fresh for the entire branch, so
`freshVal off …` leaves every existing constraint unchanged (`Constraint.holds_congr`)
while the renamed rule metas land above it. -/
def ctxTermCeil (ctx : Ctx Sig) : Nat :=
  metaCeil (ctx.flatMap Constraint.termMetas)

theorem le_ctxTermCeil_of_mem {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ ctx)
    {id : TermMetaId} (hid : id ∈ c.termMetas) : id.val < ctxTermCeil ctx :=
  metaCeil_gt (List.mem_flatMap.mpr ⟨c, hc, hid⟩)

/-- The `consumes A (.Fr nPat) off` reduction: needs an `observed A slot` already in
`ctx` (reusing its slot) plus the static side-conditions of
`actionConsumesFactU_sound`; adds `frPremise nPat slot`.  A non-`Fr` `L` is rejected. -/
def checkConsumesReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat) : Option (List (Ctx Sig)) :=
  match L with
  | .Fr nPat =>
      -- find an `observed A slot` in `ctx`, reuse its slot
      match (ctx.filterMap fun c => match c with
              | .formula (.atom true (.action A' slot)) =>
                  if A' = A then some slot else none
              | _ => none).head? with
      | none => none
      | some slot =>
        if decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckU registry A (.Fr nPat) off then
          some [Constraint.frPremise nPat slot :: ctx]
        else none
  | _ => none

/-- The `freshUnique nPat` reduction: needs two distinct slots with `frPremise nPat ·`
and `frFromFreshB`; adds their `eqIdx` (`fresh_consumed_unique`). -/
def checkFreshUniqueReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (nPat : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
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

/-- The candidate **emitter** branches for `actionOrigin A` reusing the observed
`slot`.  Each registry rule that has an action `ap` matching `A` (bindings `σ`)
becomes one branch: the emitter step is the observed step (`slot`), and its
premises `fp` were available there, surfaced as `factInState (fp.subst (σ shifted
by off)) slot` (the `off`-shift renames the rule's *undetermined* metas fresh, so
the determined ones land in the query namespace).  Rules with no matching action
contribute no branch (the actual emitter does not clash `A`, so it is among the
candidates; the clashing rules are simply not enumerated). -/
def actionOriginBranches (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (slot : TimeMetaId) : List (Ctx Sig) :=
  let off := max (metaCeil A.metas) (ctxTermCeil ctx)
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      if ap.clash A then none
      else some <|
        (match matchActionPat ap A [] with
          | some σ => lr.rule.premises.map
              (fun fp => Constraint.factInState (fp.subst (σ.toSubstOffset off)) slot)
          | none => [])
        ++ ctx

/-- The `actionOrigin A` reduction: needs an `observed A slot`; branches over the
emitter rules (`actionOriginBranches`). -/
def checkActionOriginReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) : Option (List (Ctx Sig)) :=
  match (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? with
  | none => none
  | some slot => some (actionOriginBranches registry ctx A slot)

/-- The candidate **producer** branches for `producer F` consuming a `factInState
F slot`. Each rule in the resolved proof-carrying source set with a conclusion
`fp` matching `F` (bindings `σ`)
becomes one branch: a fresh slot `p` (`ctxSlotCeil ctx`) names the producing step,
and the rule's actions `ap` are surfaced as `observed (ap.subst (σ shifted by off))
p` (the producer step `p` fired the rule, *emitting* its actions — this is what the
`contra` closer matches against the negated `Ex #j. C@j` goal).  The producer's own
premises are **not** surfaced (sufficient for `fr`, which has none). -/
def producerBranches (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) : List (Ctx Sig) :=
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  (registry.resolveSources refs F).rules.flatMap fun lr =>
    lr.rule.conclusions.filterMap fun fp =>
      if fp.clash F then none
      else some <|
        (match matchFactPat fp F [] with
          | some σ => lr.rule.actions.map
              (fun ap => Constraint.observed (ap.subst (σ.toSubstOffset off)) p)
          | none => [])
        ++ ctx

/-- The `producer F` reduction: needs a `factInState F slot`; branches over the
rules selected by `resolveSources refs F` (`producerBranches`). -/
def checkProducerReduction (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) : Option (List (Ctx Sig)) :=
  if ctx.any fun c => match c with
        | .factInState F' _ => F' = F
        | _ => false then
    some (producerBranches registry refs ctx F)
  else none

/-- Decompose one NNF connective.  Conjunction adds both children to one case;
disjunction creates one case per child.  Atoms and quantifiers require different
reductions and are rejected here. -/
def checkDecomposeFormula (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .and left right => some [[.formula left, .formula right] ++ ctx]
    | .or left right => some [[.formula left] ++ ctx, [.formula right] ++ ctx]
    | _ => none
  else none

/-- Reify one **reduction** step by **dispatching to the per-kind checker**.  Each
arm produces one refined context per case, or `none` (rejecting — sound, as
rejection carries no obligation).  The per-kind soundness lemmas
(`checkConsumes…`/`actionOrigin_sound`/`producer_sound` and the inline
`freshUnique`) mirror this split. -/
def checkReduction (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Ctx Sig))
  | .consumes A L off => checkConsumesReduction registry ctx A L off
  | .freshUnique nPat => checkFreshUniqueReduction registry ctx nPat
  | .actionOrigin A => checkActionOriginReduction registry ctx A
  | .producer F => checkProducerReduction registry refs ctx F
  | .decomposeFormula phi => checkDecomposeFormula ctx phi

/-- Reify the sole closer over the single NNF representation: complementary
signed atoms close directly; a positive action atom also closes against the
universally quantified negative action produced by `noAction`. -/
def checkCloser (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      (ctx.any fun c => match c with
        | .formula (.atom polarity atom) =>
            ctx.contains (.formula (.atom (!polarity) atom))
        | _ => false)
      || (ctx.any fun c => match c with
        | .formula (.atom true (.action A _)) =>
            ctx.any fun d => match d with
            | .formula (.allT bound (.atom false (.action A' bodySlot))) =>
                decide (A' = A ∧ bodySlot = bound)
            | _ => false
        | _ => false)

/-!
The **structural** plan checker recurses on the `Plan` tree, dispatching per
constructor.  At a `reduce` node it runs `checkReduction` then recurses on the
sub-plans against the produced contexts (one per case, via the mutually-recursive
`checkPlanList`); at a `close` leaf it runs `checkCloser`.  The nested recursion
through `cases : List (Plan Sig)` is made structural by the companion list
function, which recurses on `cases` directly (so each sub-`plan` is a subterm).
-/
mutual
/-- The structural plan checker (see the note above). `refs` supplies optional
source-refinement schemas; an empty list uses conservative raw sources. -/
def checkPlan (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close c => checkCloser ctx c
  | .reduce r cases =>
      match checkReduction registry refs ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanList registry refs ctxs cases
/-- Companion of `checkPlan`: zip the per-case contexts `ctxs` against the
sub-plans `cases` (recursing structurally on `cases`) and check each pair. -/
def checkPlanList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    List (Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ctx :: ctxs, plan :: plans =>
      checkPlan registry refs ctx plan && checkPlanList registry refs ctxs plans
end

/-- Decode the slot chosen by the `observed A ·` scan: it comes from an
`observed A slot ∈ ctx`. -/
private theorem observed_slot_mem {ctx : Ctx Sig} {A : GActionPattern Sig}
    {slot : TimeMetaId}
    (hhd : (ctx.filterMap fun c => match c with
        | .formula (.atom true (.action A' s)) => if A' = A then some s else none
        | _ => none).head? = some slot) :
    Constraint.observed A slot ∈ ctx := by
  have hmem := List.mem_of_mem_head? hhd
  rw [List.mem_filterMap] at hmem
  obtain ⟨c0, hc0mem, hc0eq⟩ := hmem
  cases c0 with
  | formula phi =>
    cases phi with
    | atom polarity atom =>
      cases polarity with
      | false => simp at hc0eq
      | true =>
        cases atom with
        | action A' s' =>
          by_cases hA : A' = A
          · subst hA; simp only [if_true, Option.some.injEq] at hc0eq
            subst hc0eq; exact hc0mem
          · simp only [if_neg hA] at hc0eq; exact absurd hc0eq (by simp)
        | tLt _ _ | tEq _ _ | mEq _ _ => simp at hc0eq
    | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
        simp at hc0eq
  | frPremise _ _ => simp at hc0eq
  | factInState _ _ => simp at hc0eq

/-- **`actionOrigin` soundness.**  In a realised context with an `observed A slot`,
`actionAtIdx_origin` exposes the actual emitting rule `R₀ ∈ registry` (it did not
clash `A`, so its emitting action `ap` matches `A` for the *realistic* projection
matcher).  `R₀`'s branch — surfacing `R₀`'s premises as `factInState`s at `slot` —
is realised by the extended valuation `freshVal off tv val`: the renamed-fresh
metas read the emitting step's valuation, recovering each premise's actual value
(`toSubstOffset_eval` via `val_agree_of_matchAction`), which `actionAtIdx_origin`
placed in the pre-state `s₁`; the original constraints survive because the offset is
fresh for the whole context (`holds_congr`). -/
theorem actionOrigin_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.actionOrigin A) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  -- recover the chosen slot
  simp only [checkReduction, checkActionOriginReduction] at hred
  cases hhd : (ctx.filterMap fun c => match c with
      | .formula (.atom true (.action A' s)) => if A' = A then some s else none
      | _ => none).head? with
  | none => rw [hhd] at hred; simp at hred
  | some slot =>
    rw [hhd] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    have hobsmem : Constraint.observed A slot ∈ ctx := observed_slot_mem hhd
    have hobs : dt.actionAtIdx (A.eval tv) (iv slot) := henv _ hobsmem
    -- the actual emitting step at `iv slot`
    obtain ⟨hi, hL, _hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
    set R₀ := dt[iv slot].lawfulRule with hR₀
    rw [GStep.mem_label] at hL
    obtain ⟨ap, hapmem, haev⟩ := hL
    let off := max (metaCeil A.metas) (ctxTermCeil ctx)
    have hAfreshEq : A.eval (freshVal off tv dt[iv slot].valuation) = A.eval tv :=
      GActionPattern.eval_freshVal (Nat.le_max_left _ _)
    -- the emitter does not clash `A` (it actually emitted `A.eval tv`), so it is a
    -- candidate and contributes a branch (the `if`-guard is `false`).
    have hnoclash : ap.clash A = false := by
      by_contra hcl
      simp only [Bool.not_eq_false] at hcl
      exact GActionPattern.clash_sound hcl dt[iv slot].valuation tv haev
    -- the branch body: premises substituted when the emitter matches, else `[]`.
    let body : Ctx Sig :=
      (match matchActionPat ap A [] with
        | some σ => R₀.rule.premises.map
            (fun fp => Constraint.factInState (fp.subst (σ.toSubstOffset off)) slot)
        | none => [])
    have hbranch : (body ++ ctx) ∈ actionOriginBranches registry ctx A slot := by
      rw [actionOriginBranches]
      simp only [List.mem_flatMap]
      refine ⟨R₀, registry.rule_mem_of_traces htr hi, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨ap, hapmem, ?_⟩
      simp only [hnoclash, Bool.false_eq_true, if_false]
      rfl
    refine ⟨_, hbranch, freshVal off tv dt[iv slot].valuation, iv, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · -- a surfaced premise constraint (only present when the emitter matched)
      show Constraint.holds _ _ _ _ c
      simp only [body] at hc
      cases hm : matchActionPat ap A [] with
      | none => rw [hm] at hc; simp at hc
      | some σ =>
        rw [hm] at hc
        rw [List.mem_map] at hc
        obtain ⟨fp, hfpmem, rfl⟩ := hc
        simp only [Constraint.holds]
        refine ⟨s₁, hpre, ?_⟩
        have hAqv : ap.eval dt[iv slot].valuation
            = A.eval (freshVal off tv dt[iv slot].valuation) := by rw [haev, hAfreshEq]
        have hagree := val_agree_of_matchAction hm hAqv
        have hbridge : (fp.subst (σ.toSubstOffset off)).eval
            (freshVal off tv dt[iv slot].valuation) = fp.eval dt[iv slot].valuation :=
          toSubstOffset_eval σ off tv dt[iv slot].valuation fp
            (fun id _ hsome => hagree id (matchActionPat_dom hm id hsome))
        rw [hbridge]
        exact hprem _ (GStep.mem_premise.mpr ⟨fp, hfpmem, rfl⟩)
    · -- an original constraint: the offset is fresh for it
      rw [Constraint.holds_congr registry dt iv c
        (fun id hid => freshVal_lt (Nat.lt_of_lt_of_le
          (le_ctxTermCeil_of_mem hc hid) (Nat.le_max_right _ _)))]
      exact henv _ hc

/-- The action analogue of `toSubstOffset_eval` (`Unify.lean` proves it for facts):
evaluating an action target — determined metas substituted, the rest renamed fresh —
under the extended valuation recovers the producing step's actual action value. -/
theorem toSubstOffset_eval_action (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (ap : GActionPattern Sig)
    (hagree : ∀ id ∈ ap.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (ap.subst (σ.toSubstOffset off)).eval (freshVal off qv val) = ap.eval val := by
  rw [GActionPattern.eval_subst]
  refine GActionPattern.eval_congr ap ?_
  intro id hid
  show (σ.toSubstOffset off id).eval (freshVal off qv val) = val id
  cases hl : σ.lookup id with
  | some t =>
    have h1 : σ.toSubstOffset off id = t := by simp [Bindings.toSubstOffset, hl]
    have h2 : σ.toSubst id = t := by simp [Bindings.toSubst, hl]
    rw [h1]; exact (h2 ▸ hagree id hid (by simp [hl])).symm
  | none =>
    have h1 : σ.toSubstOffset off id = .metaVar ⟨id.val + off⟩ := by
      simp [Bindings.toSubstOffset, hl]
    rw [h1, GTermPattern.eval_metaVar]; exact freshVal_offset id

/-- **`producer` soundness.**  In a realised context with a `factInState F slot`, the
fact `F.eval tv` was available before step `iv slot`; `fact_origin` exposes the actual
*producing* step `j < iv slot` whose rule `R₀ ∈ registry` concluded it (a conclusion
`fp` matched `F`, bindings `σ`).  `R₀`'s branch — surfacing `R₀`'s *actions* as
`observed`s at the fresh slot `p` — is realised by `freshVal off tv dt[j].valuation`
(term metas) and `iv` with `p ↦ j` (the producing step): each action of `R₀` was
emitted at `j` (`dt[j].label`), recovered by the action bridge.  Original constraints
survive: the offset is fresh (`holds_congr`) and `p` is a fresh slot (`holds_congr_iv`). -/
theorem producer_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producer F) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  -- the `factInState F slot` in `ctx`
  simp only [checkReduction, checkProducerReduction] at hred
  by_cases hany : (ctx.any fun c => match c with
      | .factInState F' _ => F' = F | _ => false) = true
  · rw [if_pos hany] at hred
    simp only [Option.some.injEq] at hred
    subst hred
    rw [List.any_eq_true] at hany
    obtain ⟨c0, hc0mem, hc0⟩ := hany
    obtain ⟨slot, hfismem, hFeq⟩ : ∃ slot, Constraint.factInState F slot ∈ ctx ∧ True := by
      cases c0 with
      | formula _ => simp at hc0
      | factInState F' s' =>
        simp only [decide_eq_true_eq] at hc0; subst hc0; exact ⟨s', hc0mem, trivial⟩
      | frPremise _ _ => simp at hc0
    clear hFeq
    -- realise it: `F.eval tv` available before `iv slot`
    obtain ⟨s, hsteps, hFmem⟩ := henv _ hfismem
    obtain ⟨j, hjlen, hji, hCj, hrulej, _hsidej⟩ := fact_origin hsteps hFmem
    set R₀ := dt[j].lawfulRule with hR₀
    have hsource : R₀ ∈ (registry.resolveSources refs F).rules :=
      (registry.resolveSources refs F).complete htr hjlen hCj
    rw [GStep.mem_conclusion] at hCj
    obtain ⟨fp, hfpmem, hcev⟩ := hCj
    let off := max (metaCeil F.metas) (ctxTermCeil ctx)
    let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    have hFfreshEq : F.eval (freshVal off tv dt[j].valuation) = F.eval tv :=
      GFactPattern.eval_freshVal (Nat.le_max_left _ _)
    -- the producing conclusion `fp` does not clash `F`
    have hnoclash : fp.clash F = false := by
      by_contra hcl
      simp only [Bool.not_eq_false] at hcl
      exact GFactPattern.clash_sound hcl dt[j].valuation tv hcev
    let body : Ctx Sig :=
      (match matchFactPat fp F [] with
        | some σ => R₀.rule.actions.map
            (fun ap => Constraint.observed (ap.subst (σ.toSubstOffset off)) p)
        | none => [])
    have hbranch : (body ++ ctx) ∈ producerBranches registry refs ctx F := by
      rw [producerBranches]
      simp only [List.mem_flatMap]
      refine ⟨R₀, hsource, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨fp, hfpmem, ?_⟩
      rw [hnoclash]
      rfl
    refine ⟨_, hbranch, freshVal off tv dt[j].valuation,
      fun s => if s = p then j else iv s, ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · -- a surfaced `observed` (only present when the conclusion matched)
      show Constraint.holds _ _ _ _ c
      simp only [body] at hc
      cases hm : matchFactPat fp F [] with
      | none => rw [hm] at hc; simp at hc
      | some σ =>
        rw [hm] at hc
        rw [List.mem_map] at hc
        obtain ⟨ap, hapmem, rfl⟩ := hc
        simp only [Constraint.observed, Constraint.holds, NNFFormula.eval,
          FormulaAtom.eval]
        -- the surfaced action value = `ap.eval dt[j].valuation`, emitted at `j`
        have hFqv : fp.eval dt[j].valuation
            = F.eval (freshVal off tv dt[j].valuation) := by rw [hcev, hFfreshEq]
        have hagree := val_agree_of_matchFact hm hFqv
        have hbridge : (ap.subst (σ.toSubstOffset off)).eval
            (freshVal off tv dt[j].valuation) = ap.eval dt[j].valuation :=
          toSubstOffset_eval_action σ off tv dt[j].valuation ap
            (fun id _ hsome => hagree id (matchFactPat_dom hm id hsome))
        rw [hbridge]
        show dt.actionAtIdx (ap.eval dt[j].valuation) (if True then j else iv p)
        rw [if_true]
        exact GDetailedTrace.actionAtIdx_intro hjlen
          (GStep.mem_label.mpr ⟨ap, hapmem, rfl⟩)
    · -- an original constraint: the offset and the slot `p` are both fresh
      rw [Constraint.holds_congr registry dt (fun s => if s = p then j else iv s) c
        (fun id hid => freshVal_lt (Nat.lt_of_lt_of_le
          (le_ctxTermCeil_of_mem hc hid) (Nat.le_max_right _ _)))]
      rw [Constraint.holds_congr_iv registry dt tv c
        (fun s hs => by
          have : s.val < ctxSlotCeil ctx := slot_lt_ctxSlotCeil hc hs
          rw [if_neg (by intro h; rw [h] at this; exact absurd this (Nat.lt_irrefl _))])]
      exact henv _ hc
  · simp only [Bool.not_eq_true] at hany
    rw [if_neg (by simp [hany])] at hred; simp at hred

/-- **Reduction soundness (the per-node obligation transfer).**  If `checkReduction`
accepts a reduction in a *realised* context, then **at least one** produced
case-context is again realised — the branch matching the step that actually fired
(for a branching reduction only that branch is realised; for the non-branching
`consumes`/`freshUnique` it is the single produced context).  Stated as `∃` (not
`∀`) so it is sound for branching reductions too; the realised branch's
realisation extends the original with what the verified primitive supplies.  This
is the heart of the structural soundness. -/
theorem checkReduction_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  obtain ⟨tv, iv, henv⟩ := hreal
  cases r with
  | decomposeFormula phi =>
    simp only [checkReduction, checkDecomposeFormula] at hred
    by_cases hm : Constraint.formula phi ∈ ctx
    · rw [if_pos (by simpa using hm)] at hred
      cases phi with
      | and left right =>
        simp only [Option.some.injEq] at hred
        subst hred
        have hab : left.eval dt tv iv ∧ right.eval dt tv iv := henv _ hm
        refine ⟨[.formula left, .formula right] ++ ctx, by simp, tv, iv, ?_⟩
        intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (h | h) | hc
        · subst c; exact hab.1
        · subst c; exact hab.2
        · exact henv _ hc
      | or left right =>
        simp only [Option.some.injEq] at hred
        subst hred
        have hab : left.eval dt tv iv ∨ right.eval dt tv iv := henv _ hm
        rcases hab with hl | hr
        · refine ⟨[.formula left] ++ ctx, by simp, tv, iv, ?_⟩
          intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with rfl | hc
          · exact hl
          · exact henv _ hc
        · refine ⟨[.formula right] ++ ctx, by simp, tv, iv, ?_⟩
          intro c hc
          simp only [List.mem_append, List.mem_singleton] at hc
          rcases hc with rfl | hc
          · exact hr
          · exact henv _ hc
      | tt | ff | atom _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ => simp at hred
    · rw [if_neg (by simpa using hm)] at hred; simp at hred
  | producer F => exact producer_sound registry refs htr ctx F ctxs hred tv iv henv
  | actionOrigin A => exact actionOrigin_sound registry refs htr ctx A ctxs hred tv iv henv
  | consumes A L off =>
    -- only `L = .Fr nPat` is accepted
    cases L with
    | In _ => simp [checkReduction, checkConsumesReduction] at hred
    | Out _ => simp [checkReduction, checkConsumesReduction] at hred
    | KD _ => simp [checkReduction, checkConsumesReduction] at hred
    | KU _ => simp [checkReduction, checkConsumesReduction] at hred
    | ProtoFact _ _ => simp [checkReduction, checkConsumesReduction] at hred
    | Fr nPat =>
      -- recover the chosen slot and the side conditions
      simp only [checkReduction, checkConsumesReduction] at hred
      -- the matched slot comes from a `filterMap … |>.head?`
      set slots := (ctx.filterMap fun c => match c with
        | .formula (.atom true (.action A' slot)) =>
            if A' = A then some slot else none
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
          have hhd' : (ctx.filterMap fun c => match c with
              | .formula (.atom true (.action A' slot)) =>
                  if A' = A then some slot else none
              | _ => none).head? = some slot := by
            rw [← hslots]
            exact hhd
          have hc0mem : Constraint.observed A slot ∈ ctx := observed_slot_mem hhd'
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
    simp only [checkReduction, checkFreshUniqueReduction] at hred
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
        | formula _ => simp at hc0eq
        | frPremise n' s' =>
          by_cases hn : n' = nPat
          · subst hn; simp only [if_true, Option.some.injEq] at hc0eq
            subst hc0eq; exact hc0mem
          · simp only [if_neg hn] at hc0eq; exact absurd hc0eq (by simp)
        | factInState _ _ => simp at hc0eq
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
          · subst h
            by_cases hst : s.val ≤ t.val
            · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.eval,
                FormulaAtom.eval] using heq
            · simpa [Constraint.eqIdx, hst, Constraint.holds, NNFFormula.eval,
                FormulaAtom.eval] using heq.symm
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
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig),
      checkPlan registry refs ctx plan = true → CtxRealized registry dt ctx → False
  | .close c, ctx, hchk, hreal => by
    cases c with
    | contra =>
      obtain ⟨tv, iv, henv⟩ := hreal
      simp only [checkPlan, checkCloser, Bool.or_eq_true] at hchk
      rcases hchk with hcomp | hforall
      · rw [List.any_eq_true] at hcomp
        obtain ⟨c0, hc0mem, hc0⟩ := hcomp
        cases c0 with
        | frPremise _ _ => simp at hc0
        | factInState _ _ => simp at hc0
        | formula phi =>
          cases phi with
          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
              simp at hc0
          | atom polarity atom =>
              simp only [List.contains_eq_mem, decide_eq_true_eq] at hc0
              have hp := henv _ hc0mem
              have hn := henv _ hc0
              cases polarity <;> simp only [Bool.not_false, Bool.not_true] at hp hn
              · exact hp hn
              · exact hn hp
      · rw [List.any_eq_true] at hforall
        obtain ⟨c0, hc0mem, hc0⟩ := hforall
        cases c0 with
        | frPremise _ _ => simp at hc0
        | factInState _ _ => simp at hc0
        | formula phi =>
          cases phi with
          | atom polarity atom =>
            cases polarity with
            | false => simp at hc0
            | true =>
              cases atom with
              | action A slot =>
                rw [List.any_eq_true] at hc0
                obtain ⟨d, hdmem, hd⟩ := hc0
                cases d with
                | frPremise _ _ => simp at hd
                | factInState _ _ => simp at hd
                | formula psi =>
                  cases psi with
                  | allT bound body =>
                    cases body with
                    | atom bodyPolarity bodyAtom =>
                      cases bodyPolarity with
                      | true => simp at hd
                      | false =>
                        cases bodyAtom with
                        | action A' bodySlot =>
                          simp only [decide_eq_true_eq] at hd
                          obtain ⟨hAA, hslot⟩ := hd
                          subst A'
                          subst bodySlot
                          have hobs : dt.actionAtIdx (GActionPattern.eval A tv) (iv slot) :=
                            henv _ hc0mem
                          have hno : ∀ k, ¬ dt.actionAtIdx (GActionPattern.eval A tv) k := by
                            simpa [Constraint.holds, NNFFormula.eval, FormulaAtom.eval,
                              TimeValuation.set] using henv _ hdmem
                          exact hno _ hobs
                        | tLt _ _ => simp at hd
                        | tEq _ _ => simp at hd
                        | mEq _ _ => simp at hd
                    | tt => simp at hd
                    | ff => simp at hd
                    | and _ _ => simp at hd
                    | or _ _ => simp at hd
                    | allM _ _ _ => simp at hd
                    | exM _ _ _ => simp at hd
                    | allT _ _ => simp at hd
                    | exT _ _ => simp at hd
                  | tt => simp at hd
                  | ff => simp at hd
                  | atom _ _ => simp at hd
                  | and _ _ => simp at hd
                  | or _ _ => simp at hd
                  | allM _ _ _ => simp at hd
                  | exM _ _ _ => simp at hd
                  | exT _ _ => simp at hd
              | tLt _ _ => simp at hc0
              | tEq _ _ => simp at hc0
              | mEq _ _ => simp at hc0
          | tt => simp at hc0
          | ff => simp at hc0
          | and _ _ => simp at hc0
          | or _ _ => simp at hc0
          | allM _ _ _ => simp at hc0
          | exM _ _ _ => simp at hc0
          | allT _ _ => simp at hc0
          | exT _ _ => simp at hc0
  | .reduce r cases, ctx, hchk, hreal => by
    -- `checkPlan (reduce r cases) = true` ⟹ `checkReduction = some ctxs`, lengths match,
    -- and `checkPlanList ctxs cases` (every case accepted).
    simp only [checkPlan] at hchk
    cases hred : checkReduction registry refs ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hlen, hlist⟩ := hchk
      -- the actual firing branch is realised (∃, not ∀ — sound for branching too)
      exact checkPlanList_sound registry refs htr hfu ctxs cases hlist hlen
        (checkReduction_sound registry refs htr hfu ctx r ctxs hred hreal)
/-- Companion induction for `checkPlan_sound`: `checkPlanList` accepts *every*
`(ctx, plan)` pair, and *some* context is realised (`∃` — for a branching reduction,
the branch of the rule that actually fired); the realised context's paired plan is
accepted, so `checkPlan_sound` on it derives `False`.  Recurses structurally through
the lists to locate the realised branch; the length match keeps `ctxs`/`cases`
aligned so the realised context always has a paired plan. -/
theorem checkPlanList_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      checkPlanList registry refs ctxs cases = true →
      ctxs.length = cases.length →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, hchk, hlen, hex => by
    simp only [checkPlanList, Bool.and_eq_true] at hchk
    obtain ⟨ctx', hmem, hreal'⟩ := hex
    rcases List.mem_cons.mp hmem with h | h
    · exact checkPlan_sound registry refs htr hfu plan ctx hchk.1 (h ▸ hreal')
    · exact checkPlanList_sound registry refs htr hfu rest plans hchk.2
        (by simpa using hlen) ⟨ctx', h, hreal'⟩
  | [], [], _, _, hex => by obtain ⟨_, hmem, _⟩ := hex; exact absurd hmem (by simp)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
end

end TamaleanCore.Refutation.Checker
