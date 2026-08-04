import TamaleanCore.ConsumeBridge
import TamaleanCore.Constraint
import TamaleanCore.Freshness
import TamaleanCore.RawSources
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

/-- The state-facing branch of `consumes`: for a non-`Fr` premise `L`, find an
`observed A slot`, check the generic action-to-premise bridge, and add
`factInState L slot`.  The offset bounds the existing context as well as `A` and
`L`, so the soundness proof may extend the term valuation with the emitting
step's hidden parameters while preserving every old constraint. -/
def checkConsumesStateReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat) : Option (List (Ctx Sig)) :=
  match (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? with
  | none => none
  | some slot =>
    if decide (metaCeil A.metas ≤ off)
        && decide (metaCeil L.metas ≤ off)
        && decide (ctxTermCeil ctx ≤ off)
        && actionConsumesFactCheckU registry A L off then
      some [Constraint.factInState L slot :: ctx]
    else none

/-- The `consumes A L off` reduction needs an `observed A slot` already in
`ctx`.  The established `Fr` behavior remains linear: it adds
`frPremise nPat slot` via `actionConsumesFactU_sound`.  Every other fact uses
the persistent/full-state bridge `actionConsumes_state` and adds
`factInState L slot`. -/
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
  | _ => checkConsumesStateReduction registry ctx A L off

/-! A focused computation: the built-in `isend` rule consumes `KU(m)` when it
emits `K(m)`, so non-linear `consumes` adds the corresponding reachable-state
constraint. -/

example :
    let t : Sig.GTerm := .const "m"
    let A : GActionPattern Sig := .K (.concrete t)
    let L : GFactPattern Sig := .KU (.concrete t)
    let registry : GRuleRegistry Sig := ⟨[AttackerRules.isend Sig]⟩
    checkConsumesReduction registry [.observed A ⟨0⟩] A L 0 =
      some [[.factInState L ⟨0⟩, .observed A ⟨0⟩]] := by
  rfl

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

/-- Rule identity and substituted side conditions shared by action-origin and
producer branches.  Their order is deterministic: identity first, then side
conditions in rule order. -/
private def ruleEvidenceConstraints (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (slot : TimeMetaId) : Ctx Sig :=
  .ruleAt lr slot :: lr.rule.sideConditions.map
    (fun c => .termCondition (c.subst (σ.toSubstOffset off)))

/-- The candidate **emitter** branches for `actionOrigin A` reusing the observed
`slot`.  Each registry rule that has an action `ap` matching `A` (bindings `σ`)
becomes one branch: the emitter step is the observed step (`slot`), and its
identity, side conditions, and premises are surfaced under the same substituted
valuation.  Rules with no matching action contribute no branch (the actual
emitter does not clash `A`, so it is among the candidates; the clashing rules are
simply not enumerated). -/
def actionOriginBranches (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (slot : TimeMetaId) : List (Ctx Sig) :=
  let off := max (metaCeil A.metas) (ctxTermCeil ctx)
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      if ap.clash A then none
      else some <|
        (match matchActionPat ap A [] with
          | some σ =>
              ruleEvidenceConstraints lr σ off slot ++
                lr.rule.premises.map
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

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let A : GActionPattern Sig := .KU t
    let ctx : Ctx Sig := [.observed A ⟨0⟩]
    let registry : GRuleRegistry Sig := ⟨[AttackerRules.pub Sig]⟩
    actionOriginBranches registry ctx A ⟨0⟩ =
      [[.ruleAt (AttackerRules.pub Sig) ⟨0⟩,
        .termCondition (.isConst t), .observed A ⟨0⟩]] := by
  rfl

/-- Constraints surfaced for the matched producer's premises.  Every premise is
available in the state before the producer.  A `Fr n` premise additionally gets
the linear `frPremise n p` view needed by `freshUnique`. -/
private def producerPremiseConstraints (premises : List (GFactPattern Sig))
    (σ : Bindings Sig) (off : Nat) (p : TimeMetaId) : Ctx Sig :=
  premises.flatMap fun fp =>
    match fp with
    | .Fr n =>
        let n' := n.subst (σ.toSubstOffset off)
        [.factInState (.Fr n') p, .frPremise n' p]
    | _ => [.factInState (fp.subst (σ.toSubstOffset off)) p]

/-- The evidence exposed by one successfully matched producer: rule identity,
side conditions, actions, then premises, preserving rule order within each group. -/
private def producerMatchedBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : Ctx Sig :=
  ruleEvidenceConstraints lr σ off p ++
    lr.rule.actions.map
        (fun ap => Constraint.observed (ap.subst (σ.toSubstOffset off)) p)
      ++ producerPremiseConstraints lr.rule.premises σ off p

/-- Select the concrete state bound whose reachable fact is being explained.
The first occurrence makes producer ordering deterministic when a context
contains the same fact at several slots. -/
private def firstFactSlot? (ctx : Ctx Sig) (F : GFactPattern Sig) :
    Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .factInState F' slot => if F' = F then some slot else none
    | _ => none).head?

/-- Conditional evidence for a non-projectable producer.  Every rule parameter
is shifted to a fresh source namespace; equality of the freshened conclusion
and the open query is retained argument-by-argument. -/
private def producerConditionalBody (lr : GLawfulProtocolRule Sig)
    (source query : GFactPattern Sig) (off : Nat)
    (producer consumer : TimeMetaId) : Ctx Sig :=
  let empty : Bindings Sig := []
  let shiftedSource := source.subst (empty.toSubstOffset off)
  let equations := (RawSources.factEquations shiftedSource query).getD []
  producerMatchedBody lr empty off producer ++
    equations.map (fun equation => Constraint.eqTerm equation.1 equation.2) ++
    [Constraint.ltIdx producer consumer]

/-- The candidate **producer** branches for `producer F` consuming a `factInState
F slot`. Each rule in the resolved proof-carrying source set with a conclusion
`fp` matching `F` (bindings `σ`) becomes one branch: a fresh slot `p`
(`ctxSlotCeil ctx`) names the producing step.  The rule's substituted actions are
surfaced as observations, and its substituted premises as facts available before
`p`, following the rule identity and side conditions (with an additional linear
view for `Fr`).  When directional projection matching fails, the producer is
freshened and retained with argument-wise message equations instead of losing
the case or returning an unchanged context. -/
def producerBranches (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) : List (Ctx Sig) :=
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  match firstFactSlot? ctx F with
  | none => []
  | some consumer =>
      (registry.resolveSources refs F).rules.flatMap fun lr =>
        lr.rule.conclusions.filterMap fun fp =>
          if fp.clash F then none
          else some <|
            (match matchFactPat fp F [] with
              | some σ =>
                  producerMatchedBody lr σ off p ++
                    [Constraint.ltIdx p consumer]
              | none => producerConditionalBody lr fp F off p consumer)
            ++ ctx

/-! Focused producer computations: ordinary premises become `factInState`, and
fresh premises additionally retain their linear view. -/

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .In t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := ⟨[AttackerRules.isend Sig]⟩
    producerBranches registry [] ctx F =
      [[.ruleAt (AttackerRules.isend Sig) ⟨1⟩,
        .observed (.K t) ⟨1⟩, .factInState (.KU t) ⟨1⟩,
        .ltIdx ⟨1⟩ ⟨0⟩,
        .factInState F ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .KU t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := ⟨[AttackerRules.pub Sig]⟩
    producerBranches registry [] ctx F =
      [[.ruleAt (AttackerRules.pub Sig) ⟨1⟩,
        .termCondition (.isConst t), .observed (.KU t) ⟨1⟩,
        .ltIdx ⟨1⟩ ⟨0⟩,
        .factInState F ⟨0⟩]] := by
  rfl

example :
    let t : Sig.GTermPattern := .concrete (.const "m")
    let F : GFactPattern Sig := .KU t
    let ctx : Ctx Sig := [.factInState F ⟨0⟩]
    let registry : GRuleRegistry Sig := ⟨[AttackerRules.genFresh Sig]⟩
    producerBranches registry [] ctx F =
      [[.ruleAt (AttackerRules.genFresh Sig) ⟨1⟩,
        .observed (.KU t) ⟨1⟩, .factInState (.Fr t) ⟨1⟩,
        .frPremise t ⟨1⟩, .ltIdx ⟨1⟩ ⟨0⟩,
        .factInState F ⟨0⟩]] := by
  rfl

/-!
## Property-independent raw-source saturation

The one-step branches above are the materialisation of `RawSources.Cert` cases.
The following bounded preprocessor repeatedly plugs every newly surfaced
premise into that same split.  Alternatives are represented by the result list;
all premises of one producer are queued together, so conjunction is preserved.

Stopping never discards a constraint.  A partial leaf records why expansion
stopped while its `factInState` remains in `context`, allowing a subsequent
user-proved `SourceRefinement` or an explicit plan step to handle it.
-/

/-- One saturated raw-source case and its still-open deconstructions. -/
structure RawSourceBranch (Sig : GProtocolSignature) where
  context : Ctx Sig
  partials : List (RawSources.PartialLeaf Sig)
  deriving DecidableEq

private structure RawOpen (Sig : GProtocolSignature) where
  query : GFactPattern Sig
  slot : TimeMetaId
  deriving DecidableEq

private def rawOpensAt (slot : TimeMetaId) (ctx : Ctx Sig) : List (RawOpen Sig) :=
  ctx.filterMap fun constraint =>
    match constraint with
    | .factInState query querySlot =>
        if querySlot = slot then some ⟨query, querySlot⟩ else none
    | _ => none

private def partialAtBound (query : GFactPattern Sig) : RawSources.PartialReason :=
  match query with
  | .KD _ | .KU _ => .openKnowledge
  | _ => .depthBound

private def addPartial (leaf : RawSources.PartialLeaf Sig)
    (branch : RawSourceBranch Sig) : RawSourceBranch Sig :=
  { branch with partials := leaf :: branch.partials }

/-- Recursive case composition.  `fuel` bounds the number of open obligations
processed on a path; it is not a trace bound.  Every recursive expansion first
checks the exhaustive immediate certificate generated from the registry. -/
def saturateRawSources (registry : GRuleRegistry Sig)
    (database : RawSources.Database Sig) :
    Nat → List (GFactPattern Sig) → Ctx Sig → List (RawOpen Sig) →
      List (RawSourceBranch Sig)
  | 0, _, ctx, pendingFacts =>
      [{ context := ctx
         partials := pendingFacts.map fun entry =>
           ⟨entry.query, partialAtBound entry.query⟩ }]
  | _ + 1, _, ctx, [] => [⟨ctx, []⟩]
  | fuel + 1, visited, ctx, entry :: rest =>
      let pending := Constraint.factInState entry.query entry.slot
      if !ctx.contains pending then
        (saturateRawSources registry database fuel visited ctx rest).map
          (addPartial ⟨entry.query, .unsupported⟩)
      else
        let shape := RawSources.canonicalPattern entry.query
        if database.loopBreakers.contains (RawSources.FactClass.ofPattern entry.query) &&
            visited.contains shape then
          (saturateRawSources registry database fuel visited ctx rest).map
            (addPartial ⟨entry.query, .loopBreaker⟩)
        else
          let cert := database.certificate registry entry.query
          if !RawSources.check registry cert then
            (saturateRawSources registry database fuel visited ctx rest).map
              (addPartial ⟨entry.query, .unsupported⟩)
          else
            (producerBranches registry [] ctx entry.query).flatMap fun child =>
              let producer : TimeMetaId := ⟨ctxSlotCeil ctx⟩
              let newOpens := rawOpensAt producer child
              saturateRawSources registry database fuel (shape :: visited) child
                (newOpens ++ rest)

/-- Generate checked raw-source cases from a reusable precomputed database. -/
def rawSourcePreprocessWith (registry : GRuleRegistry Sig)
    (database : RawSources.Database Sig) (fuel : Nat)
    (ctx : Ctx Sig) (query : GFactPattern Sig) : List (RawSourceBranch Sig) :=
  match firstFactSlot? ctx query with
  | none => []
  | some slot => saturateRawSources registry database fuel [] ctx [⟨query, slot⟩]

/-- Generate the checked, reusable raw-source cases for one reachable query.
The computation depends only on the registry, query, and generic bounds; it
does not inspect a theorem, trigger action, protected term, or escape formula. -/
def rawSourcePreprocess (registry : GRuleRegistry Sig) (fuel : Nat)
    (ctx : Ctx Sig) (query : GFactPattern Sig) : List (RawSourceBranch Sig) :=
  rawSourcePreprocessWith registry (RawSources.precompute registry) fuel ctx query

def rawSourceContexts (registry : GRuleRegistry Sig) (fuel : Nat)
    (ctx : Ctx Sig) (query : GFactPattern Sig) : List (Ctx Sig) :=
  (rawSourcePreprocess registry fuel ctx query).map RawSourceBranch.context

/-- The `producer F` reduction needs an exact `factInState F slot`.  It first
validates the registry-derived immediate certificate.  A matching user
`SourceRefinement` may then provide its proved normalizer or sharper immediate
cover.  With no matching refinement, the property-independent raw analysis
performs bounded recursive saturation and retains explicit partial leaves. -/
def checkProducerReduction (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) : Option (List (Ctx Sig)) :=
  if ctx.any fun c => match c with
        | .factInState F' _ => F' = F
        | _ => false then
    let rawDatabase := RawSources.precompute registry
    let rawCert := rawDatabase.certificate registry F
    if rawDatabase.check registry && RawSources.check registry rawCert then
      match registry.resolveRefinement? refs F with
      | some refined =>
          match refined.normalizer with
          | some normalizer =>
              match normalizer.reduce ctx with
              | some ctxs => some ctxs
              | none => some (producerBranches registry refs ctx F)
          | none => some (producerBranches registry refs ctx F)
      | none =>
          some (rawSourceContexts registry RawSources.defaultFuel ctx F)
    else none
  else none

/-- Open a positive existential action at a fresh time slot.  Only the canonical
NNF shape `exT bound (atom true (action A bound))` is accepted.  The original
formula remains in the context; the new observation records its witness in the
same single formula representation used by every trace-level constraint. -/
def checkOpenExistsAction (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .exT bound (.atom true (.action A bodySlot)) =>
        if bodySlot = bound then
          let witnessSlot : TimeMetaId := ⟨ctxSlotCeil ctx⟩
          some [Constraint.observed A witnessSlot :: ctx]
        else none
    | _ => none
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

private def hasObservedTrigger (ctx : Ctx Sig) (trigger : GActionPattern Sig) : Bool :=
  ctx.any fun constraint =>
    match constraint with
    | .formula (.atom true (.action action _)) => decide (action = trigger)
    | _ => false

private def hasConstructibleFact (ctx : Ctx Sig) (protectedTerm : Sig.GTermPattern) : Bool :=
  ctx.any fun constraint =>
    match constraint with
    | .factInState (.KU term) _ => decide (term = protectedTerm)
    | _ => false

private theorem hasObservedTrigger_exists {ctx : Ctx Sig}
    {trigger : GActionPattern Sig} (h : hasObservedTrigger ctx trigger = true) :
    ∃ slot, Constraint.observed trigger slot ∈ ctx := by
  rw [hasObservedTrigger, List.any_eq_true] at h
  obtain ⟨constraint, hmem, hmatch⟩ := h
  cases constraint with
  | formula phi =>
      cases phi with
      | atom polarity atom =>
          cases polarity with
          | false => simp at hmatch
          | true =>
              cases atom with
              | action action slot =>
                  simp only [decide_eq_true_eq] at hmatch
                  subst action
                  exact ⟨slot, by simpa [Constraint.observed] using hmem⟩
              | tLt _ _ | tEq _ _ | mEq _ _ => simp at hmatch
      | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
          simp at hmatch
  | frPremise _ _ | factInState _ _ | termCondition _ | ruleAt _ _ => simp at hmatch

private theorem hasConstructibleFact_exists {ctx : Ctx Sig}
    {protectedTerm : Sig.GTermPattern}
    (h : hasConstructibleFact ctx protectedTerm = true) :
    ∃ slot, Constraint.factInState (.KU protectedTerm) slot ∈ ctx := by
  rw [hasConstructibleFact, List.any_eq_true] at h
  obtain ⟨constraint, hmem, hmatch⟩ := h
  cases constraint with
  | factInState fact slot =>
      cases fact with
      | KU term =>
          simp only [decide_eq_true_eq] at hmatch
          subst term
          exact ⟨slot, hmem⟩
      | In _ | Out _ | Fr _ | KD _ | ProtoFact _ _ => simp at hmatch
  | formula _ | frPremise _ _ | termCondition _ | ruleAt _ _ => simp at hmatch

/-- Recheck every generic premise used by `TriggerSecrecyCert` before a plan may
apply the certificate.  All inputs are finite registry/certificate data. -/
def triggerSecrecyCertificateCheck (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (trigger : GActionPattern Sig) (protectedTerm : Sig.GTermPattern)
    (escape : GActionPattern Sig) (outputGuard : OutputGuardCert.PC.Cert Sig)
    (certificate : TriggerSecrecyCert.Cert Sig) : Bool :=
  DeductionBoundary.kdSourceCoverCheck registry axioms &&
    FreshSecrecy.kuSourceCoverCheck registry &&
    FreshSecrecy.freshPayloadCheck registry &&
    registry.frFromFreshB &&
    InputKnowledge.inputSourceCoverCheck registry &&
    OutputGuardCert.PC.check registry axioms escape outputGuard &&
    TriggerSecrecyCert.check registry axioms trigger protectedTerm escape certificate

/-- Checked downstream secrecy consequence.  The escape schema is shifted into
a fresh metavariable namespace and observed at a fresh abstract time slot. -/
def checkTriggerSecrecyReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (trigger : GActionPattern Sig) (protectedTerm : Sig.GTermPattern)
    (escape : GActionPattern Sig) (outputGuard : OutputGuardCert.PC.Cert Sig)
    (certificate : TriggerSecrecyCert.Cert Sig) : Option (List (Ctx Sig)) :=
  if triggerSecrecyCertificateCheck registry axioms trigger protectedTerm
      escape outputGuard certificate &&
      hasObservedTrigger ctx trigger && hasConstructibleFact ctx protectedTerm then
    let empty : Bindings Sig := []
    let off := ctxTermCeil ctx
    let escaped := escape.subst (empty.toSubstOffset off)
    let witness : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    some [Constraint.observed escaped witness :: ctx]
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
  | .openExistsAction phi => checkOpenExistsAction ctx phi
  | .decomposeFormula phi => checkDecomposeFormula ctx phi
  | .triggerSecrecy axioms trigger protectedTerm escape outputGuard certificate =>
      checkTriggerSecrecyReduction registry ctx axioms trigger protectedTerm
        escape outputGuard certificate

/-- A message-universal negative action can refute an observed action when the
negative pattern uses no term meta other than its bound message variable and
matching that variable against the observed pattern succeeds. -/
private def allMActionMatches (x : TermMetaId)
    (Aneg A : GActionPattern Sig) : Bool :=
  Aneg.metas.all (fun id => decide (id = x)) &&
    (matchActionPat Aneg A []).isSome

/-- A successful `allMActionMatches` supplies the ground message with which to
instantiate the universal formula. -/
private theorem allMActionMatches_sound (x : TermMetaId)
    (Aneg A : GActionPattern Sig) (h : allMActionMatches x Aneg A = true)
    (tv : Sig.TermValuation) :
    ∃ t, Aneg.eval (tv.set x t) = A.eval tv := by
  simp only [allMActionMatches, Bool.and_eq_true] at h
  obtain ⟨hmetas, hsome⟩ := h
  cases hm : matchActionPat Aneg A [] with
  | none => simp [hm] at hsome
  | some σ =>
      refine ⟨(σ.toSubst x).eval tv, ?_⟩
      have hpat : Aneg.subst σ.toSubst = A :=
        GActionPattern.matchActionPat_sound hm
      calc
        Aneg.eval (tv.set x ((σ.toSubst x).eval tv)) =
            Aneg.eval (fun id => (σ.toSubst id).eval tv) := by
          apply GActionPattern.eval_congr
          intro id hid
          have hidEq : id = x :=
            of_decide_eq_true ((List.all_eq_true.mp hmetas) id hid)
          subst id
          simp [TermValuation.set]
        _ = (Aneg.subst σ.toSubst).eval tv :=
          (GActionPattern.eval_subst σ.toSubst Aneg tv).symm
        _ = A.eval tv := by rw [hpat]

/-- Check whether one constraint universally forbids the observed action `A`.
Besides the existing time-universal form, this recognizes the message/time
universal form generated by negating `∃ X #i. A(X) @ #i`. -/
private def checkUniversalNegativeAction (A : GActionPattern Sig) :
    Constraint Sig → Bool
  | .formula (.allT bound (.atom false (.action Aneg bodySlot))) =>
      decide (Aneg = A ∧ bodySlot = bound)
  | .formula (.allM .msg x
      (.allT bound (.atom false (.action Aneg bodySlot)))) =>
      decide (bodySlot = bound) && allMActionMatches x Aneg A
  | _ => false

/-- Soundness of the two universal-negative action shapes recognized above. -/
private theorem checkUniversalNegativeAction_sound
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (A : GActionPattern Sig) (slot : TimeMetaId) (d : Constraint Sig)
    (hobs : dt.actionAtIdx (A.eval tv) (iv slot))
    (hd : d.holds registry dt tv iv)
    (hchk : checkUniversalNegativeAction A d = true) : False := by
  cases d with
  | frPremise _ _ => simp [checkUniversalNegativeAction] at hchk
  | factInState _ _ => simp [checkUniversalNegativeAction] at hchk
  | termCondition _ => simp [checkUniversalNegativeAction] at hchk
  | ruleAt _ _ => simp [checkUniversalNegativeAction] at hchk
  | formula psi =>
      cases psi with
      | allT bound body =>
          cases body with
          | atom polarity atom =>
              cases polarity with
              | true => simp [checkUniversalNegativeAction] at hchk
              | false =>
                  cases atom with
                  | action Aneg bodySlot =>
                      simp only [checkUniversalNegativeAction,
                        decide_eq_true_eq] at hchk
                      obtain ⟨hA, hslot⟩ := hchk
                      subst Aneg
                      subst bodySlot
                      have hno : ∀ k, ¬ dt.actionAtIdx (A.eval tv) k := by
                        simpa [Constraint.holds, NNFFormula.eval, FormulaAtom.eval,
                          TimeValuation.set] using hd
                      exact hno _ hobs
                  | tLt _ _ | tEq _ _ | mEq _ _ =>
                      simp [checkUniversalNegativeAction] at hchk
          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
              simp [checkUniversalNegativeAction] at hchk
      | allM sort x body =>
          cases sort with
          | fresh => simp [checkUniversalNegativeAction] at hchk
          | pub => simp [checkUniversalNegativeAction] at hchk
          | msg =>
              cases body with
              | allT bound inner =>
                  cases inner with
                  | atom polarity atom =>
                      cases polarity with
                      | true => simp [checkUniversalNegativeAction] at hchk
                      | false =>
                          cases atom with
                          | action Aneg bodySlot =>
                              simp only [checkUniversalNegativeAction,
                                Bool.and_eq_true, decide_eq_true_eq] at hchk
                              obtain ⟨hslot, hmatch⟩ := hchk
                              subst bodySlot
                              obtain ⟨t, heval⟩ :=
                                allMActionMatches_sound x Aneg A hmatch tv
                              have hno := hd t (by trivial) (iv slot)
                              have hno' :
                                  ¬ dt.actionAtIdx (Aneg.eval (tv.set x t)) (iv slot) := by
                                simpa [NNFFormula.eval, FormulaAtom.eval,
                                  TimeValuation.set] using hno
                              apply hno'
                              rw [heval]
                              exact hobs
                          | tLt _ _ | tEq _ _ | mEq _ _ =>
                              simp [checkUniversalNegativeAction] at hchk
                  | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
                      simp [checkUniversalNegativeAction] at hchk
              | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | exT _ _ =>
                  simp [checkUniversalNegativeAction] at hchk
      | tt | ff | atom _ _ | and _ _ | or _ _ | exM _ _ _ | exT _ _ =>
          simp [checkUniversalNegativeAction] at hchk

/-- Reify the sole closer over the single NNF representation: complementary
signed atoms close directly; a positive action atom also closes against a
universally quantified negative action, optionally underneath one message
universal whose bound variable accounts for every meta in the negative action;
and two distinct rules cannot both have fired at the same trace slot. -/
def checkCloser (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      (ctx.any fun c => match c with
        | .formula (.atom polarity atom) =>
            ctx.contains (.formula (.atom (!polarity) atom))
        | _ => false)
      || (ctx.any fun c => match c with
        | .formula (.atom true (.action A _)) =>
            ctx.any (checkUniversalNegativeAction A)
        | _ => false)
      || (ctx.any fun c => match c with
        | .ruleAt rule slot =>
            ctx.any fun d => match d with
              | .ruleAt other otherSlot =>
                  decide (otherSlot = slot ∧ other ≠ rule)
              | _ => false
        | _ => false)

/-! Focused computation checks for the two logical forms above. -/

example (registry : GRuleRegistry Sig) (A : GActionPattern Sig) :
    let phi : NNFFormula Sig :=
      .exT ⟨0⟩ (.atom true (.action A ⟨0⟩))
    checkReduction registry [] [.formula phi] (.openExistsAction phi) =
      some [[.observed A ⟨1⟩, .formula phi]] := by
  simp [checkReduction, checkOpenExistsAction, ctxSlotCeil,
    Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
    FormulaAtom.toTrace, TraceFormula.timeMetas]

example (t : Sig.GTerm) :
    let x : TermMetaId := ⟨0⟩
    let bound : TimeMetaId := ⟨0⟩
    let observed : GActionPattern Sig := .K (.concrete t)
    let negative : GActionPattern Sig := .K (.metaVar x)
    checkCloser
      [.observed observed ⟨1⟩,
       .formula (.allM .msg x
         (.allT bound (.atom false (.action negative bound))))]
      .contra = true := by
  rfl

example :
    checkCloser
      [.ruleAt (AttackerRules.pub Sig) ⟨0⟩,
       .ruleAt (AttackerRules.genFresh Sig) ⟨0⟩]
      .contra = true := by
  rfl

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
  | termCondition _ => simp at hc0eq
  | ruleAt _ _ => simp at hc0eq

/-- Soundness of the state-facing `consumes` branch.  The generic bridge places
`L` in the state before the observed action's step under `freshVal`; the checked
context bound makes that valuation extension invisible to all old constraints. -/
private theorem checkConsumesStateReduction_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat)
    (ctxs : List (Ctx Sig))
    (hred : checkConsumesStateReduction registry ctx A L off = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkConsumesStateReduction] at hred
  set slots := (ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A' slot)) =>
        if A' = A then some slot else none
    | _ => none) with hslots
  cases hhd : slots.head? with
  | none => rw [hhd] at hred; simp at hred
  | some slot =>
    rw [hhd] at hred
    by_cases hcond : (decide (metaCeil A.metas ≤ off)
        && decide (metaCeil L.metas ≤ off)
        && decide (ctxTermCeil ctx ≤ off)
        && actionConsumesFactCheckU registry A L off) = true
    · simp only [if_pos hcond, Option.some.injEq] at hred
      subst hred
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hoff, _hLoff⟩, hctxoff⟩, hchk⟩ := hcond
      have hhd' : (ctx.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? = some slot := by
        rw [← hslots]
        exact hhd
      have hobsmem : Constraint.observed A slot ∈ ctx := observed_slot_mem hhd'
      have hobs : dt.actionAtIdx (A.eval tv) (iv slot) := henv _ hobsmem
      obtain ⟨s₀, hpre, hLmem⟩ :=
        actionConsumes_state registry hoff hchk htr tv hobs
      let tv' : Sig.TermValuation :=
        freshVal off tv (dt[iv slot]'hobs.1).valuation
      refine ⟨_, List.mem_singleton.mpr rfl, tv', iv, ?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨s₀, hpre, hLmem⟩
      · rw [Constraint.holds_congr registry dt iv c
          (fun id hid => freshVal_lt (Nat.lt_of_lt_of_le
            (le_ctxTermCeil_of_mem hc hid) hctxoff))]
        exact henv _ hc
    · simp only [if_neg hcond] at hred
      exact absurd hred (by simp)

/-- The term analogue of `toSubstOffset_eval`: determined rule parameters use
the matcher substitution and undetermined parameters read the producing step's
valuation through `freshVal`. -/
private theorem toSubstOffset_eval_term (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (t : Sig.GTermPattern)
    (hagree : ∀ id ∈ t.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (t.subst (σ.toSubstOffset off)).eval (freshVal off qv val) = t.eval val := by
  rw [GTermPattern.eval_subst]
  refine GTermPattern.eval_congr t ?_
  intro id hid
  show (σ.toSubstOffset off id).eval (freshVal off qv val) = val id
  cases hl : σ.lookup id with
  | some value =>
    have h1 : σ.toSubstOffset off id = value := by
      simp [Bindings.toSubstOffset, hl]
    have h2 : σ.toSubst id = value := by simp [Bindings.toSubst, hl]
    rw [h1]
    exact (h2 ▸ hagree id hid (by simp [hl])).symm
  | none =>
    have h1 : σ.toSubstOffset off id = .metaVar ⟨id.val + off⟩ := by
      simp [Bindings.toSubstOffset, hl]
    rw [h1, GTermPattern.eval_metaVar]
    exact freshVal_offset id

/-- Substituted source-rule side conditions hold under the same extended
valuation as their matched actions/facts. -/
private theorem toSubstOffset_eval_condition (σ : Bindings Sig) (off : Nat)
    (qv val : Sig.TermValuation) (condition : GTermCondition Sig.toGTermSignature)
    (hagree : ∀ id ∈ condition.metas, (σ.lookup id).isSome →
      val id = (σ.toSubst id).eval (freshVal off qv val)) :
    (condition.subst (σ.toSubstOffset off)).eval (freshVal off qv val) ↔
      condition.eval val := by
  cases condition with
  | isFresh t | isConst t =>
      simp only [GTermCondition.subst, GTermCondition.eval]
      rw [toSubstOffset_eval_term σ off qv val t hagree]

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
    obtain ⟨hi, hL, _hrule, hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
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
        | some σ =>
            ruleEvidenceConstraints R₀ σ off slot ++
              R₀.rule.premises.map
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
    · -- surfaced rule identity, side conditions, and premises
      show Constraint.holds _ _ _ _ c
      simp only [body] at hc
      cases hm : matchActionPat ap A [] with
      | none => rw [hm] at hc; simp at hc
      | some σ =>
        rw [hm] at hc
        have hAqv : ap.eval dt[iv slot].valuation
            = A.eval (freshVal off tv dt[iv slot].valuation) := by rw [haev, hAfreshEq]
        have hagree := val_agree_of_matchAction hm hAqv
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · -- the exact rule fired at this slot, or one of its side conditions
          simp only [ruleEvidenceConstraints, List.mem_cons] at hc
          rcases hc with rfl | hc
          · simp only [Constraint.holds]
            exact ⟨hi, by simp [R₀]⟩
          · rw [List.mem_map] at hc
            obtain ⟨condition, hcondition, rfl⟩ := hc
            apply (toSubstOffset_eval_condition σ off tv dt[iv slot].valuation
              condition (fun id _ hsome =>
                hagree id (matchActionPat_dom hm id hsome))).mpr
            exact hside condition (by simpa [R₀] using hcondition)
        · -- a premise available in the emitter's pre-state
          rw [List.mem_map] at hc
          obtain ⟨fp, hfpmem, rfl⟩ := hc
          simp only [Constraint.holds]
          refine ⟨s₁, hpre, ?_⟩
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

private theorem firstFactSlot_mem {ctx : Ctx Sig} {F : GFactPattern Sig}
    {slot : TimeMetaId} (hslot : firstFactSlot? ctx F = some slot) :
    Constraint.factInState F slot ∈ ctx := by
  unfold firstFactSlot? at hslot
  have hmem := List.mem_of_mem_head? hslot
  rw [List.mem_filterMap] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  cases c with
  | factInState F' slot' =>
      by_cases hF : F' = F
      · subst F'
        simp only [if_true, Option.some.injEq] at heq
        subst slot'
        exact hc
      · simp [hF] at heq
  | formula _ | frPremise _ _ | termCondition _ | ruleAt _ _ => simp at heq

private theorem firstFactSlot_exists {ctx : Ctx Sig} {F : GFactPattern Sig}
    (hF : ∃ slot, Constraint.factInState F slot ∈ ctx) :
    ∃ slot, firstFactSlot? ctx F = some slot := by
  obtain ⟨slot, hmem⟩ := hF
  have hlisted : slot ∈ (ctx.filterMap fun c => match c with
      | .factInState F' slot' => if F' = F then some slot' else none
      | _ => none) := by
    rw [List.mem_filterMap]
    exact ⟨_, hmem, by simp⟩
  cases hslots : (ctx.filterMap fun c => match c with
      | .factInState F' slot' => if F' = F then some slot' else none
      | _ => none) with
  | nil => rw [hslots] at hlisted; simp at hlisted
  | cons first rest =>
      exact ⟨first, by simp [firstFactSlot?, hslots]⟩

/-- **Immediate conditional producer soundness.**  Every possible source is a
branch.  Projection matches retain the compact substituted branch; otherwise
all source parameters are freshened and argument equations relate the source
conclusion to the open query.  In both cases the branch contains all rule
evidence and the strict producer-before-consumer ordering. -/
private theorem producerBranches_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (ctx : Ctx Sig) (F : GFactPattern Sig)
    (hF : ∃ slot, Constraint.factInState F slot ∈ ctx)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ producerBranches registry refs ctx F,
      CtxRealized registry dt ctx' := by
  obtain ⟨consumer, hconsumer⟩ := firstFactSlot_exists hF
  have hfismem := firstFactSlot_mem hconsumer
  obtain ⟨s, hsteps, hFmem⟩ := henv _ hfismem
  obtain ⟨j, hjlen, hji, hsource, hCj, hsidej, s₀, hpre₀, hprem⟩ :=
    (registry.resolveSources refs F).producer htr hsteps hFmem
  set R₀ := dt[j].lawfulRule with hR₀
  rw [GStep.mem_conclusion] at hCj
  obtain ⟨fp, hfpmem, hcev⟩ := hCj
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  let tv' := freshVal off tv dt[j].valuation
  let iv' : TimeValuation := fun slot => if slot = p then j else iv slot
  have hivp : iv' p = j := by simp [iv']
  have hconsumerLt : consumer.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hfismem (by simp [Constraint.timeMetas])
  have hconsumerNe : consumer ≠ p := by
    intro hEq
    rw [hEq] at hconsumerLt
    change ctxSlotCeil ctx < ctxSlotCeil ctx at hconsumerLt
    exact Nat.lt_irrefl _ hconsumerLt
  have hivconsumer : iv' consumer = iv consumer := by
    simp [iv', hconsumerNe]
  have hFfreshEq : F.eval tv' = F.eval tv :=
    GFactPattern.eval_freshVal (Nat.le_max_left _ _)
  have hnoclash : fp.clash F = false := by
    by_contra hcl
    simp only [Bool.not_eq_false] at hcl
    exact GFactPattern.clash_sound hcl dt[j].valuation tv hcev
  let body : Ctx Sig :=
    match matchFactPat fp F [] with
    | some σ => producerMatchedBody R₀ σ off p ++ [Constraint.ltIdx p consumer]
    | none => producerConditionalBody R₀ fp F off p consumer
  have hbranch : (body ++ ctx) ∈ producerBranches registry refs ctx F := by
    rw [producerBranches]
    simp only [hconsumer, List.mem_flatMap]
    refine ⟨R₀, hsource, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨fp, hfpmem, ?_⟩
    rw [hnoclash]
    rfl
  have matchedBodyHolds (σ : Bindings Sig)
      (hagree : ∀ id, (σ.lookup id).isSome →
        dt[j].valuation id = (σ.toSubst id).eval tv') :
      ∀ c ∈ producerMatchedBody R₀ σ off p,
        c.holds registry dt tv' iv' := by
    intro c hc
    simp only [producerMatchedBody] at hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rw [List.mem_append] at hc
      rcases hc with hc | hc
      · simp only [ruleEvidenceConstraints, List.mem_cons] at hc
        rcases hc with rfl | hc
        · simp only [Constraint.holds]
          exact ⟨by simpa [hivp] using hjlen, by simp [hivp, R₀]⟩
        · rw [List.mem_map] at hc
          obtain ⟨condition, hcondition, rfl⟩ := hc
          apply (toSubstOffset_eval_condition σ off tv dt[j].valuation
            condition (fun id _ hsome => hagree id hsome)).mpr
          exact hsidej condition (by simpa [R₀] using hcondition)
      · rw [List.mem_map] at hc
        obtain ⟨ap, hapmem, rfl⟩ := hc
        simp only [Constraint.observed, Constraint.holds, NNFFormula.eval,
          FormulaAtom.eval]
        have hbridge : (ap.subst (σ.toSubstOffset off)).eval tv' =
            ap.eval dt[j].valuation :=
          toSubstOffset_eval_action σ off tv dt[j].valuation ap
            (fun id _ hsome => hagree id hsome)
        rw [hbridge]
        simpa [iv', p] using GDetailedTrace.actionAtIdx_intro hjlen
          (GStep.mem_label.mpr ⟨ap, hapmem, rfl⟩)
    · rw [producerPremiseConstraints, List.mem_flatMap] at hc
      obtain ⟨prem, hpremRule, hc⟩ := hc
      have hpstate : Constraint.holds registry dt tv' iv'
          (.factInState (prem.subst (σ.toSubstOffset off)) p) := by
        simp only [Constraint.holds]
        refine ⟨s₀, ?_, ?_⟩
        · simpa [iv', p] using hpre₀
        · have hbridge : (prem.subst (σ.toSubstOffset off)).eval tv' =
              prem.eval dt[j].valuation :=
            toSubstOffset_eval σ off tv dt[j].valuation prem
              (fun id _ hsome => hagree id hsome)
          rw [hbridge]
          exact hprem _ (GStep.mem_premise.mpr ⟨prem, hpremRule, rfl⟩)
      cases prem with
      | Fr n =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact hpstate
          · simp only [Constraint.holds]
            have hraw : GFact.Fr (n.eval dt[j].valuation) ∈
                filterLinear (dt[j]'hjlen).premise := by
              refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
              exact GStep.mem_premise.mpr ⟨GFactPattern.Fr n, hpremRule, rfl⟩
            have hbridge :
                (GFactPattern.Fr (n.subst (σ.toSubstOffset off))).eval tv' =
                  (GFactPattern.Fr n).eval dt[j].valuation :=
              toSubstOffset_eval σ off tv dt[j].valuation (.Fr n)
                (fun id _ hsome => hagree id hsome)
            simp only [GFactPattern.eval] at hbridge
            refine ⟨by simpa [iv', p] using hjlen, ?_⟩
            simpa [iv', p, hbridge] using hraw
      | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
          simp only [List.mem_singleton] at hc
          subst c
          exact hpstate
  refine ⟨_, hbranch, tv', iv', ?_⟩
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · simp only [body] at hc
    cases hm : matchFactPat fp F [] with
    | some σ =>
        rw [hm] at hc
        rcases List.mem_append.mp hc with hc | hc
        · have hFqv : fp.eval dt[j].valuation = F.eval tv' := by
            rw [hcev, hFfreshEq]
          have hagree := val_agree_of_matchFact hm hFqv
          exact matchedBodyHolds σ
            (fun id hsome => hagree id (matchFactPat_dom hm id hsome)) c hc
        · simp only [List.mem_singleton] at hc
          subst c
          simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.eval,
            FormulaAtom.eval, hivp, hivconsumer] using hji
    | none =>
        rw [hm] at hc
        simp only [producerConditionalBody] at hc
        let empty : Bindings Sig := []
        let shifted := fp.subst (empty.toSubstOffset off)
        have hshift : shifted.eval tv' = fp.eval dt[j].valuation :=
          toSubstOffset_eval empty off tv dt[j].valuation fp
            (fun _ _ hsome => by simp [empty, Bindings.lookup] at hsome)
        have hground : shifted.eval tv' = F.eval tv' := by
          rw [hshift, hcev, hFfreshEq]
        obtain ⟨equations, hequations⟩ :=
          RawSources.factEquations_complete_of_eval_eq hground
        simp only [empty, shifted] at hequations
        simp [hequations] at hc
        rcases hc with hc | hc | hc
        · exact matchedBodyHolds empty
            (fun _ hsome => by simp [empty, Bindings.lookup] at hsome) c hc
        · obtain ⟨lhs, rhs, heqmem, hcEq⟩ := hc
          subst c
          simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.eval,
            FormulaAtom.eval]
          exact RawSources.factEquations_sound hequations hground (lhs, rhs) heqmem
        · subst c
          simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.eval,
            FormulaAtom.eval, hivp, hivconsumer] using hji
  · rw [Constraint.holds_congr registry dt iv' c
      (fun id hid => freshVal_lt (Nat.lt_of_lt_of_le
        (le_ctxTermCeil_of_mem hc hid) (Nat.le_max_right _ _)))]
    rw [Constraint.holds_congr_iv registry dt tv c
      (fun slot hslot => by
        have hlt : slot.val < ctxSlotCeil ctx := slot_lt_ctxSlotCeil hc hslot
        simp only [iv']
        rw [if_neg (by
          intro heq
          rw [heq] at hlt
          exact Nat.lt_irrefl _ hlt)])]
    exact henv _ hc

/-- Bounded raw-source saturation is conservative.  A realised input reaches a
realised saturated or partial branch; fuel exhaustion and loop breaking cannot
create a contradiction because they retain the input context unchanged. -/
theorem saturateRawSources_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (database : RawSources.Database Sig)
      (fuel : Nat) (visited : List (GFactPattern Sig))
      (ctx : Ctx Sig) (opens : List (RawOpen Sig)),
      CtxRealized registry dt ctx →
      ∃ branch ∈ saturateRawSources registry database fuel visited ctx opens,
        CtxRealized registry dt branch.context := by
  intro database fuel
  induction fuel with
  | zero =>
      intro visited ctx opens hreal
      let branch : RawSourceBranch Sig :=
        { context := ctx
          partials := opens.map fun entry =>
            ⟨entry.query, partialAtBound entry.query⟩ }
      exact ⟨branch, by simp [branch, saturateRawSources], hreal⟩
  | succ fuel ih =>
      intro visited ctx opens hreal
      cases opens with
      | nil =>
          exact ⟨⟨ctx, []⟩, by simp [saturateRawSources], hreal⟩
      | cons entry rest =>
          simp only [saturateRawSources]
          split
          next _hmissing =>
            obtain ⟨branch, hbranch, hbranchReal⟩ := ih visited ctx rest hreal
            refine ⟨addPartial ⟨entry.query, .unsupported⟩ branch,
              List.mem_map.mpr ⟨branch, hbranch, rfl⟩, ?_⟩
            simpa [addPartial] using hbranchReal
          next hpresent =>
            split
            next _hloop =>
              obtain ⟨branch, hbranch, hbranchReal⟩ := ih visited ctx rest hreal
              refine ⟨addPartial ⟨entry.query, .loopBreaker⟩ branch,
                List.mem_map.mpr ⟨branch, hbranch, rfl⟩, ?_⟩
              simpa [addPartial] using hbranchReal
            next _hnloop =>
              split
              next _hbadCert =>
                obtain ⟨branch, hbranch, hbranchReal⟩ := ih visited ctx rest hreal
                refine ⟨addPartial ⟨entry.query, .unsupported⟩ branch,
                  List.mem_map.mpr ⟨branch, hbranch, rfl⟩, ?_⟩
                simpa [addPartial] using hbranchReal
              next _hgoodCert =>
                have hmem : Constraint.factInState entry.query entry.slot ∈ ctx := by
                  simpa using hpresent
                obtain ⟨tv, iv, henv⟩ := hreal
                obtain ⟨child, hchild, hchildReal⟩ :=
                  producerBranches_sound registry [] htr ctx entry.query
                    ⟨entry.slot, hmem⟩ tv iv henv
                let producer : TimeMetaId := ⟨ctxSlotCeil ctx⟩
                obtain ⟨branch, hbranch, hbranchReal⟩ :=
                  ih (RawSources.canonicalPattern entry.query :: visited) child
                    (rawOpensAt producer child ++ rest) hchildReal
                refine ⟨branch, List.mem_flatMap.mpr ⟨child, hchild, ?_⟩,
                  hbranchReal⟩
                simpa [producer] using hbranch

theorem rawSourcePreprocess_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (fuel : Nat) (ctx : Ctx Sig) (query : GFactPattern Sig)
    (hquery : ∃ slot, Constraint.factInState query slot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ branch ∈ rawSourcePreprocess registry fuel ctx query,
      CtxRealized registry dt branch.context := by
  obtain ⟨slot, hslot⟩ := firstFactSlot_exists hquery
  simp only [rawSourcePreprocess, rawSourcePreprocessWith, hslot]
  exact saturateRawSources_sound registry htr
    (RawSources.precompute registry) fuel [] ctx [⟨query, slot⟩] hreal

theorem rawSourceContexts_sound (registry : GRuleRegistry Sig)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (fuel : Nat) (ctx : Ctx Sig) (query : GFactPattern Sig)
    (hquery : ∃ slot, Constraint.factInState query slot ∈ ctx)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ rawSourceContexts registry fuel ctx query,
      CtxRealized registry dt ctx' := by
  obtain ⟨branch, hbranch, hbranchReal⟩ :=
    rawSourcePreprocess_sound registry htr fuel ctx query hquery hreal
  exact ⟨branch.context, List.mem_map.mpr ⟨branch, hbranch, rfl⟩, hbranchReal⟩

/-- **`producer` dispatch soundness.**  Automatic raw saturation is justified by
`rawSourceContexts_sound`.  A matching user refinement remains proof carrying:
its normalizer supplies the realised branch directly, or its immediate cover is
handled by `producerBranches_sound`. -/
theorem producer_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx (.producer F) = some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkProducerReduction] at hred
  by_cases hany : (ctx.any fun c => match c with
      | .factInState F' _ => F' = F | _ => false) = true
  · rw [if_pos hany] at hred
    have hF : ∃ slot, Constraint.factInState F slot ∈ ctx := by
      rw [List.any_eq_true] at hany
      obtain ⟨c0, hc0mem, hc0⟩ := hany
      cases c0 with
      | formula _ => simp at hc0
      | factInState F' slot =>
        simp only [decide_eq_true_eq] at hc0
        subst F'
        exact ⟨slot, hc0mem⟩
      | frPremise _ _ => simp at hc0
      | termCondition _ => simp at hc0
      | ruleAt _ _ => simp at hc0
    by_cases hcert :
        (let rawDatabase := RawSources.precompute registry
         rawDatabase.check registry &&
           RawSources.check registry (rawDatabase.certificate registry F)) = true
    · rw [if_pos hcert] at hred
      cases hrefined : registry.resolveRefinement? refs F with
      | none =>
          rw [hrefined] at hred
          simp only [Option.some.injEq] at hred
          subst ctxs
          exact rawSourceContexts_sound registry htr RawSources.defaultFuel
            ctx F hF ⟨tv, iv, henv⟩
      | some refined =>
          rw [hrefined] at hred
          simp only at hred
          cases hnormalizer : refined.normalizer with
          | none =>
              rw [hnormalizer] at hred
              simp only [Option.some.injEq] at hred
              subst ctxs
              exact producerBranches_sound registry refs htr ctx F hF tv iv henv
          | some normalizer =>
              rw [hnormalizer] at hred
              simp only at hred
              cases hnormalize : normalizer.reduce ctx with
              | none =>
                  rw [hnormalize] at hred
                  simp only [Option.some.injEq] at hred
                  subst ctxs
                  exact producerBranches_sound registry refs htr ctx F hF tv iv henv
              | some normalizedCtxs =>
                  rw [hnormalize] at hred
                  simp only [Option.some.injEq] at hred
                  subst ctxs
                  exact normalizer.sound htr hfu hnormalize hF ⟨tv, iv, henv⟩
    · rw [if_neg hcert] at hred
      simp at hred
  · simp only [Bool.not_eq_true] at hany
    rw [if_neg (by simp [hany])] at hred
    simp at hred

/-- Soundness of the checked trigger-secrecy plan step.  The certificate theorem
provides an existential escape valuation and time; both are installed in fresh
checker namespaces, preserving every old constraint. -/
theorem triggerSecrecy_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) (ctx : Ctx Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (trigger : GActionPattern Sig) (protectedTerm : Sig.GTermPattern)
    (escape : GActionPattern Sig) (outputGuard : OutputGuardCert.PC.Cert Sig)
    (certificate : TriggerSecrecyCert.Cert Sig) (ctxs : List (Ctx Sig))
    (hred : checkReduction registry refs ctx
      (.triggerSecrecy axioms trigger protectedTerm escape outputGuard certificate) =
        some ctxs)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  simp only [checkReduction, checkTriggerSecrecyReduction] at hred
  let checks := triggerSecrecyCertificateCheck registry axioms trigger
    protectedTerm escape outputGuard certificate
  let applicable := checks && hasObservedTrigger ctx trigger &&
    hasConstructibleFact ctx protectedTerm
  by_cases happlicable : applicable = true
  · rw [if_pos happlicable] at hred
    simp only [Option.some.injEq] at hred
    subst ctxs
    simp only [applicable, Bool.and_eq_true] at happlicable
    obtain ⟨⟨hchecks, htriggerB⟩, hconstructibleB⟩ := happlicable
    simp only [checks, triggerSecrecyCertificateCheck, Bool.and_eq_true] at hchecks
    obtain ⟨⟨⟨⟨⟨⟨hKD, hKU⟩, hPayload⟩, hFr⟩, hInput⟩, hOutput⟩,
      hcertificate⟩ := hchecks
    obtain ⟨triggerSlot, htriggerMem⟩ := hasObservedTrigger_exists htriggerB
    obtain ⟨knowledgeSlot, hknowledgeMem⟩ :=
      hasConstructibleFact_exists hconstructibleB
    have htrigger : dt.actionAtIdx (trigger.eval tv) (iv triggerSlot) := by
      simpa [Constraint.observed, Constraint.holds, NNFFormula.eval,
        FormulaAtom.eval] using henv _ htriggerMem
    obtain ⟨knowledgeState, hknowledgePrefix, hconstructible⟩ :=
      henv _ hknowledgeMem
    obtain ⟨escapeValuation, escapeAt, hescape⟩ :=
      TriggerSecrecyCert.trigger_and_KU_implies_actionEscape
        registry axioms hKD hKU hPayload hFr hInput trigger protectedTerm
        escape outputGuard hOutput certificate hcertificate htr hfu tv
        htrigger hknowledgePrefix hconstructible
    let empty : Bindings Sig := []
    let off := ctxTermCeil ctx
    let escaped := escape.subst (empty.toSubstOffset off)
    let witness : TimeMetaId := ⟨ctxSlotCeil ctx⟩
    let tv' := freshVal off tv escapeValuation
    let iv' : TimeValuation := fun slot => if slot = witness then escapeAt else iv slot
    have hbridge : escaped.eval tv' = escape.eval escapeValuation :=
      toSubstOffset_eval_action empty off tv escapeValuation escape
        (fun _ _ hsome => by simp [empty, Bindings.lookup] at hsome)
    refine ⟨Constraint.observed escaped witness :: ctx, List.mem_singleton.mpr rfl,
      tv', iv', ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [Constraint.observed, Constraint.holds, NNFFormula.eval,
        FormulaAtom.eval]
      rw [hbridge]
      simpa [iv', witness] using hescape
    · rw [Constraint.holds_congr registry dt iv' c
        (fun id hid => freshVal_lt (by
          simpa [off] using le_ctxTermCeil_of_mem hc hid))]
      rw [Constraint.holds_congr_iv registry dt tv c
        (fun slot hslot => by
          have hlt := slot_lt_ctxSlotCeil hc hslot
          simp only [iv']
          rw [if_neg (by
            intro heq
            rw [heq] at hlt
            exact Nat.lt_irrefl _ hlt)])]
      exact henv _ hc
  · rw [if_neg happlicable] at hred
    simp at hred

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
  | triggerSecrecy axioms trigger protectedTerm escape outputGuard certificate =>
    exact triggerSecrecy_sound registry refs htr hfu ctx axioms trigger protectedTerm
      escape outputGuard certificate ctxs hred tv iv henv
  | openExistsAction phi =>
    simp only [checkReduction, checkOpenExistsAction] at hred
    by_cases hm : Constraint.formula phi ∈ ctx
    · rw [if_pos (by simpa using hm)] at hred
      cases phi with
      | exT bound body =>
          cases body with
          | atom polarity atom =>
              cases polarity with
              | false => simp at hred
              | true =>
                  cases atom with
                  | action A bodySlot =>
                      simp only at hred
                      by_cases hslot : bodySlot = bound
                      · rw [if_pos hslot] at hred
                        simp only [Option.some.injEq] at hred
                        subst hred
                        subst bodySlot
                        have hex : ∃ k, dt.actionAtIdx (A.eval tv) k := by
                          simpa [Constraint.holds, NNFFormula.eval, FormulaAtom.eval,
                            TimeValuation.set] using henv _ hm
                        obtain ⟨k, hk⟩ := hex
                        let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
                        let iv' : TimeValuation := fun s => if s = p then k else iv s
                        refine ⟨Constraint.observed A p :: ctx, by simp [p],
                          tv, iv', ?_⟩
                        intro c hc
                        rcases List.mem_cons.mp hc with rfl | hc
                        · simpa [Constraint.observed, Constraint.holds,
                            NNFFormula.eval, FormulaAtom.eval, iv', p] using hk
                        · have hagree : ∀ s ∈ c.timeMetas, iv' s = iv s := by
                            intro s hs
                            have hlt : s.val < ctxSlotCeil ctx :=
                              slot_lt_ctxSlotCeil hc hs
                            simp only [iv']
                            rw [if_neg (by
                              intro heq
                              rw [heq] at hlt
                              exact Nat.lt_irrefl _ hlt)]
                          rw [Constraint.holds_congr_iv registry dt tv c hagree]
                          exact henv _ hc
                      · rw [if_neg hslot] at hred
                        simp at hred
                  | tLt _ _ | tEq _ _ | mEq _ _ => simp at hred
          | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
              simp at hred
      | tt | ff | atom _ _ | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ =>
          simp at hred
    · rw [if_neg (by simpa using hm)] at hred
      simp at hred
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
  | producer F => exact producer_sound registry refs htr hfu ctx F ctxs hred tv iv henv
  | actionOrigin A => exact actionOrigin_sound registry refs htr ctx A ctxs hred tv iv henv
  | consumes A L off =>
    cases L with
    | In t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.In t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | Out t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.Out t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | KD t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.KD t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | KU t =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.KU t) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
    | ProtoFact f ts =>
      exact checkConsumesStateReduction_sound registry htr ctx A (.ProtoFact f ts) off ctxs
        (by simpa [checkReduction, checkConsumesReduction] using hred) tv iv henv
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
        | termCondition _ => simp at hc0eq
        | ruleAt _ _ => simp at hc0eq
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
* `close contra`: `checkCloser` exhibits either complementary formula atoms,
  an observed action forbidden by a universal negative, or two distinct rules
  assigned to the same slot; their realisations clash.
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
      rcases hchk with (hcomp | hforall) | hrules
      · rw [List.any_eq_true] at hcomp
        obtain ⟨c0, hc0mem, hc0⟩ := hcomp
        cases c0 with
        | frPremise _ _ => simp at hc0
        | factInState _ _ => simp at hc0
        | termCondition _ => simp at hc0
        | ruleAt _ _ => simp at hc0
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
        | termCondition _ => simp at hc0
        | ruleAt _ _ => simp at hc0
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
                exact checkUniversalNegativeAction_sound dt tv iv A slot d
                  (henv _ hc0mem) (henv _ hdmem) hd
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
      · rw [List.any_eq_true] at hrules
        obtain ⟨c0, hc0mem, hc0⟩ := hrules
        cases c0 with
        | formula _ => simp at hc0
        | frPremise _ _ => simp at hc0
        | factInState _ _ => simp at hc0
        | termCondition _ => simp at hc0
        | ruleAt rule slot =>
          rw [List.any_eq_true] at hc0
          obtain ⟨d, hdmem, hd⟩ := hc0
          cases d with
          | formula _ => simp at hd
          | frPremise _ _ => simp at hd
          | factInState _ _ => simp at hd
          | termCondition _ => simp at hd
          | ruleAt other otherSlot =>
            simp only [decide_eq_true_eq] at hd
            obtain ⟨rfl, hne⟩ := hd
            obtain ⟨hrlen, hrule⟩ := henv _ hc0mem
            obtain ⟨holen, hother⟩ := henv _ hdmem
            exact hne (hother.symm.trans hrule)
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
