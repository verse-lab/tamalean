import TamaleanCore.RefutationChecker
import TamaleanCore.LinearCollision
import TamaleanCore.PlanEncoding

/-!
# Refutation search (Phase A) — the untrusted plan synthesizer

Constructs a `Refutation.Plan` by searching **in the verified checker's own
state space**: the search state is a context `Ctx Sig`, the sole transition
function is `Checker.checkReduction` (which computes every successor context,
including all fresh metavariables and slots — the solver never invents them),
and the sole leaf test is the checker's own leaf closer `Checker.checkCloserT`.
Acceptance by `checkPlan` is therefore **by construction**: every emitted node
records a transition the checker itself performed.

The solver contributes only *choice*:
* a **move generator** proposing candidate `Reduction`s whose parameters are
  read off the context (observed actions, reachable facts, equations,
  formulas) — `chaseMoves` concatenates the per-family generators in priority
  order, so experimenting with the ranking is reordering those lines;
  `acceptedMoves` puts immediate wins first, then the nonce splits
  (`splitAtoms`, else `splitEq`), then the rest;
* a **driver**: a greedy pass first (Tamarin-style — commit to the first
  applicable candidate, only the checker's case splits branch), then a
  depth-bounded backtracking DFS with iterative deepening as fallback.

Being untrusted, nothing here carries a soundness obligation; the verified
`checkPlan`/`checkPlan_sound` re-checks whatever is emitted.
-/

namespace TamaleanCore.Refutation.Search

open TamaleanCore TamaleanCore.Refutation.Checker


variable {Sig : GProtocolSignature}

/-- The search's leaf test: the checker's own leaf closer, so every leaf the search
closes is one `checkPlan` accepts. -/
@[inline] def leafCloses (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  Checker.checkCloserF registry.theory.freshSafe ctx .contra
      registry.theory.constructorStructural
    || Checker.clashEquation registry ctx
    || Checker.openContra registry ctx
    || Checker.sortedClash registry ctx
    || Checker.atomDistinctClash registry ctx
    || Checker.timeGuardClash registry ctx

/-- **Tripwire.**  `leafCloses` is `checkCloserT` written out (calling `checkCloserT` itself
from the interpreted search measured 14% slower on MinimalPSK); if the checker's closer
changes, this stops being `rfl`. -/
example (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    leafCloses registry ctx = Checker.checkCloserT registry ctx .contra := rfl

/-! ## Context scans (read-only views of the constraint store) -/

/-- Observed actions `A @ slot`, in context order (newest first). -/
def observedList (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) => some (A, s)
    | _ => none

/-- Reachable facts `factInState F slot`, in context order. -/
def factInStateList (ctx : Ctx Sig) : List (GFactPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .factInState F s => some (F, s)
    | _ => none

/-- Positive term equations `a = b`, in context order. -/
def eqTermList (ctx : Ctx Sig) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.mEq a b)) => some (a, b)
    | _ => none

/-- Formula constraints, in context order. -/
def formulaList (ctx : Ctx Sig) : List (NNFFormula Sig) :=
  ctx.filterMap fun c => match c with
    | .formula phi => some phi
    | _ => none

/-- Fresh-premise views `frPremise n slot`, in context order. -/
def frPremiseList (ctx : Ctx Sig) : List (Sig.GTermPattern × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .frPremise n s => some (n, s)
    | _ => none

/-- Is some rule identity recorded at `slot`? -/
def hasRuleAt (ctx : Ctx Sig) (slot : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .ruleAt _ s => s = slot
    | _ => false

/-- Keep only the first occurrence per key (the checker's scans always take
the frontmost match). -/
def dedupFirstAux [BEq α] (seen : List α) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: rest =>
      if seen.contains a then dedupFirstAux seen rest
      else (a, b) :: dedupFirstAux (a :: seen) rest

def dedupFirst [BEq α] (l : List (α × β)) : List (α × β) :=
  dedupFirstAux [] l

/-! ## Per-path memos

Three move families produce always-fresh output (new slots / freshened
metas), so the generic progress guard cannot stop their repetition; they are
gated by memos instead. -/

/-- A fact's **skeleton**: every metavariable collapsed to one canonical hole,
so structurally-identical facts over different fresh metas (the attacker
regress `KU(?7), KU(?14), KU(?18), …`) share a key.  Concrete subterms are
kept, so different protocol facts stay distinct. -/
def factSkeleton (F : GFactPattern Sig) : GFactPattern Sig :=
  F.subst (fun _ => .metaVar ⟨0⟩)

structure Memo (Sig : GProtocolSignature) where
  /-- Exact `producer` facts already chased on this path.  Never chase the
  identical fact twice — a pure-waste repeat. -/
  chased : List (GFactPattern Sig) := []
  /-- Formulas already decomposed / opened. -/
  opened : List (NNFFormula Sig) := []

/-- Max times one fact-**skeleton** (metavariables erased) may be chased on a
single path.  The corpus never chases a skeleton more than twice per path
(e.g. `psk` for the accepted registration and the honest-replay
registration); beyond that is the attacker fresh-meta regress — the
loop-detection backstop that Tamarin's precomputed sources provide
implicitly. -/
def chaseBound : Nat := 2

/-- The bound for protocol state facts under a carrier whose constructors are not
structural (DH, xor).  Their producers are protocol rules, whose lineages end at
registration and `Fr`, so they do not regress; injective agreement over DH needs three
sessions of one role on a path (measured; a fourth only made the search chase more).  Under
constructor-structural carriers (free, or destructor equations only, such as MinimalPSK)
the corpus never needs more than `chaseBound`, and a higher bound only makes the search
chase more. -/
def protoChaseBound : Nat := 3

/-- May `F` still be chased, given the facts chased so far?  `wide` raises the bound for
protocol state facts to `protoChaseBound`. -/
def Memo.mayChase (memo : Memo Sig) (F : GFactPattern Sig) (wide : Bool := false) : Bool :=
  let bound := match F with
    | .ProtoFact _ _ => if wide then protoChaseBound else chaseBound
    | _ => chaseBound
  !memo.chased.contains F
    && (memo.chased.countP (fun G => factSkeleton G == factSkeleton F) < bound)

def Memo.update (_ctx : Ctx Sig) (memo : Memo Sig) : Reduction Sig → Memo Sig
  | .producer F => { memo with chased := F :: memo.chased }
  | .decomposeFormula phi | .openExistsAction phi | .openExistsFormula phi =>
      { memo with opened := phi :: memo.opened }
  | _ => memo

/-! ## Move families

Pure enumeration: every proposed tuple is read off the context or the
registry; validity is always `checkReduction`'s to decide. -/

/-- `decomposeFormula` on ∧/∨, `openExistsAction` on `∃#i. A@#i`,
`openExistsFormula` on other time existentials. -/
def formulaMoves (ctx : Ctx Sig) (memo : Memo Sig) : List (Reduction Sig) :=
  (formulaList ctx).filterMap fun phi =>
    if memo.opened.contains phi then none else
    match phi with
    | .and _ _ | .or _ _ => some (.decomposeFormula phi)
    | .exT bound (.atom true (.action A bodySlot)) =>
        if bodySlot = bound then
          -- context-derived gate (the memo's intent, robust to per-step invocation
          -- with a fresh memo, e.g. the interactive `chase`): an existential whose
          -- witness observation is already present is never worth reopening
          if ctx.any fun c => match c with
              | .formula (.atom true (.action A' _)) => A' == A
              | _ => false then none
          else some (.openExistsAction phi)
        else some (.openExistsFormula phi)
    | .exT _ _ => some (.openExistsFormula phi)
    | _ => none

/-- `freshUnique n` whenever two distinct steps hold a fresh premise on the
same nonce pattern. -/
def freshUniqueMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let frs := frPremiseList ctx
  ((frs.map (·.1)).eraseDups).filterMap fun n =>
    match (frs.filter fun (n', _) => n' == n).map (·.2) with
    | s :: rest => if rest.any (· ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- `conclusionEq F G s t` for two distinct recorded conclusions of one shape at steps the
context identifies (the same slot, or `#s = #t`), one orientation per unordered pair.  The
single-conclusion gate is the checker's. -/
def conclusionEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let concls := ctx.filterMap fun c => match c with
    | .conclusionAt F s => some (F, s)
    | _ => none
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let slotEq : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s = t || teqs.contains (s, t) || teqs.contains (t, s)
  (concls.zipIdx).flatMap fun ((F, s), i) =>
    (concls.zipIdx).filterMap fun ((G, t), j) =>
      if i < j && slotEq s t && F ≠ G && (sourceFactEquations F G).isSome then
        some (.conclusionEq F G s t)
      else none

/-- `freshUniqueMoves`, with the nonce patterns compared as the checker's `sameNonce` does:
after substituting the context's definitions, under a carrier whose constructors are not
structural. -/
def freshUniqueMovesE (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if registry.theory.constructorStructural then freshUniqueMoves ctx else
  let defs := ctxDefs registry.theory ctx
  let k := defs.length + 1
  let frs := (frPremiseList ctx).map fun (n, s) => (resolveN defs k n, n, s)
  ((frs.map (·.1)).eraseDups).filterMap fun r =>
    match frs.filter (fun x => x.1 == r) with
    | (_, n, s) :: rest => if rest.any (fun x => x.2.2 ≠ s) then some (.freshUnique n) else none
    | [] => none

/-- `stepActionEq A₁ A₂` for distinct observed actions at the same (or
`tEq`-linked) slots with a rule identity present, one orientation per
unordered pair.  The uniqueness gate is the checker's. -/
def stepActionEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let obs := observedList ctx
  -- the context's slot equations and rule slots, read once (not once per pair)
  let teqs := ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq s t)) => some (s, t)
    | _ => none
  let ruled := ctx.filterMap fun c => match c with
    | .ruleAt _ s => some s
    | _ => none
  let slotEq : TimeMetaId → TimeMetaId → Bool := fun s t =>
    s = t || teqs.contains (s, t) || teqs.contains (t, s)
  (obs.zipIdx).flatMap fun ((A₁, s), i) =>
    (obs.zipIdx).filterMap fun ((A₂, t), j) =>
      if i < j && slotEq s t && (ruled.contains s || ruled.contains t) && A₁ ≠ A₂ then
        some (.stepActionEq A₁ A₂)
      else none

/-- `decomposeTermEq` on equations between same-headed, same-arity function
applications. -/
def decomposeTermEqMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  (eqTermList ctx).filterMap fun (l, r) =>
    match l, r with
    | .func f as, .func g bs =>
        if f = g && as.length == bs.length then some (.decomposeTermEq l r)
        else none
    | _, _ => none

/-- `rewriteObserved A src dst`, restricted to metaVar→metaVar oriented
toward the LOWER meta id (the antecedent side) — this both matches the
corpus and well-founds rewriting. -/
def rewriteObservedMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let obs := observedList ctx
  let eqs := eqTermList ctx
  obs.flatMap fun (A, _) =>
    eqs.filterMap fun (a, b) =>
      match a, b with
      | .metaVar i, .metaVar j =>
          if i.val = j.val then none
          else
            let (src, dst) : Sig.GTermPattern × Sig.GTermPattern :=
              if j.val < i.val then (a, b) else (b, a)
            if A.replaceP src dst ≠ A then some (.rewriteObserved A src dst)
            else none
      | _, _ => none

/-- `rewriteFact F src dst`, oriented from an open metavariable toward a
structured term (or toward the lower id for two metavariables).  This is the
bridge from a theory-aware origin equation such as `?m = exp(g,x)` to the
canonical fact query `KU(exp(g,x))`, on which source refinements operate. -/
def rewriteFactMoves (ctx : Ctx Sig) (renames : Bool := true) : List (Reduction Sig) :=
  let facts := factInStateList ctx
  let eqs := eqTermList ctx
  facts.flatMap fun (F, _) =>
    eqs.filterMap fun (a, b) =>
      let oriented : Option (Sig.GTermPattern × Sig.GTermPattern) :=
        match a, b with
        | .metaVar i, .metaVar j =>
            if i.val = j.val || !renames then none
            else if j.val < i.val then some (a, b) else some (b, a)
        | .metaVar _, _ => some (a, b)
        | _, .metaVar _ => some (b, a)
        | _, _ => none
      match oriented with
      | some (src, dst) =>
          if F.replaceP src dst ≠ F then some (.rewriteFact F src dst) else none
      | none => none

/-- `chainUnique` for an action observed at two distinct slots: the chain
certificate comes from the existing untrusted lineage search. -/
def chainUniqueMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  let obs := observedList ctx
  let collidable := (obs.filterMap fun (A, s) =>
    if obs.any fun (A', t) => A' == A && t ≠ s then some A else none).eraseDups
  collidable.filterMap fun A =>
    let off := max (metaCeil A.metas) (ctxTermCeil ctx)
    (findChainCollision registry A A off 8).map fun (mval, idxs) =>
      .chainUnique A (.metaVar ⟨mval⟩) (buildChain registry A off idxs) off

/-- `consumes A L off` for each observed action and each premise of a
registry rule whose action matches it; premises with hidden parameters are
freshened past `off` and rejected by the checker's ceiling gate. -/
def consumesMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Reduction Sig) :=
  (observedList ctx).flatMap fun (A, _) =>
    let off := max (metaCeil A.metas) (ctxTermCeil ctx)
    registry.rules.flatMap fun lr =>
      (lr.rule.actions.filterMap fun ap => matchActionPat ap A []).flatMap fun σ =>
        lr.rule.premises.map fun fp =>
          .consumes A (fp.subst (σ.toSubstOffset off)) off

/-- `actionOrigin A` for observed actions whose slot carries no rule identity
yet (the gate doubles as the anti-loop guard).  `actionOrigin A` reaches only the newest
observation of `A`; an older observation of the same pattern at another slot gets
`actionOriginAt A slot`. -/
def actionOriginMoves (ctx : Ctx Sig) : List (Reduction Sig) :=
  let obs := observedList ctx
  let newest := dedupFirst obs
  (newest.filterMap fun (A, s) =>
    if hasRuleAt ctx s then none else some (.actionOrigin A))
  ++ (obs.filterMap fun (A, s) =>
    if hasRuleAt ctx s || newest.contains (A, s) then none
    else some (.actionOriginAt A s))

/-- Is `F` attacker knowledge (`KU`/`KD`)?  These are the derivations that
regress without bound, so they may be chased **only** through a source
refinement (the sound finite abstraction). -/
def isAttackerFact : GFactPattern Sig → Bool
  | .KU _ | .KD _ => true
  | _ => false

/-- Does the resolved source set carry a refinement for `F` **that engages in this
context**?  Pattern-level matching is not enough: a catch-all schema (`.KU (mv 0)`)
matches every attacker fact but may *decline* the concrete context (guard-based
`alternatives` returning `none`), in which case the checker falls back to the raw
producer split — exactly the unbounded regress this gate exists to prevent.  So the
gate consults `alternatives ctx`, mirroring `checkProducerReduction`. -/
def hasRefinement (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (F : GFactPattern Sig) :
    Bool :=
  match (registry.resolveSources refs F).refined with
  | some r => (r.alternatives ctx).isSome
  | none => false

/-- Does the context already pin a rule instance that could produce the fact
occurrence `F` at `slot` — an edge `p < slot` whose step is a rule with a
conclusion matching `F`?  This is Tamarin's *solved premise* (a premise with an
incoming edge), read off the context rather than off a search path.

It is a **display** notion, deliberately not a search gate: `ltIdx` edges are
also introduced by reductions other than the producer split, so a rule that
merely happens to be ordered before `slot` and could conclude a same-shaped
fact reads as a producer here.  Suppressing a move on that basis would deny the
search a step it needs; suppressing a *listing* only hides an entry the user
can still type.  The applicable-steps list uses it; `producerMoves` does not.

The judgement is per **occurrence**, never per fact: a second protocol session
contributes its own facts at its own slots, and solving one session's premise
must not retire the other's — a fact stays chasable while any occurrence of it
is still open. -/
def hasProducerAt (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom true (.tLt p s)) =>
        s = slot && ctx.any fun c' => match c' with
          | .ruleAt R q =>
              q = p && R.rule.conclusions.any fun fp =>
                !fp.clash F && (matchFactPat fp F []).isSome
          | _ => false
    | _ => false

/-- `producer F` frontmost-first over unchased reachable facts.  Attacker
facts are chased only when a refinement abstracts them; a fact-skeleton is
chased at most `chaseBound` times per path (loop backstop); `.Fr` facts are
demoted last (they matter only for Fresh-witness leaves). -/
def producerMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  let facts := dedupFirst (factInStateList ctx)
  let allowed := facts.filter fun (F, _) =>
    memo.mayChase F (wide := !registry.theory.constructorStructural)
      && (!isAttackerFact F || hasRefinement registry refs ctx F)
  let (frFacts, rest) := allowed.partition fun (F, _) =>
    match F with | .Fr _ => true | _ => false
  -- under a carrier with equations, solve protocol state facts first (Tamarin's ranking): they
  -- pin the sessions and their nonces' sorts, which the equation splits need, before the
  -- search follows network inputs into further sessions
  let rest := if registry.theory.constructorStructural then rest
    else (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => true | _ => false)
      ++ (rest.filter fun (F, _) => match F with | .ProtoFact _ _ => false | _ => true)
  (rest ++ frFacts).map fun (F, _) => .producer F

/-- Rename every metavariable of `F` except `keep` to a fresh one at `off` and above: the
chain top that `consumerCollide` matches consumed facts against. -/
def generalizeExcept (keep : TermMetaId) (off : Nat) (F : GFactPattern Sig) : GFactPattern Sig :=
  let others := (F.metas.filter (· ≠ keep)).eraseDups
  F.subst fun m =>
    if m = keep then .metaVar m
    else match others.findIdx? (· == m) with
      | some i => .metaVar ⟨off + i⟩
      | none => .metaVar m

/-- `consumerCollide` for two consumed (`premiseAt`) instances of one linear fact, at
distinct slots, whose lineage bottoms at a fresh name they share.  Skipped for
constructor-structural carriers (free, or destructor equations only), where `chainUnique`
reads the nonce off the actions directly. -/
def consumerCollideMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if registry.theory.constructorStructural then [] else
  let prems := ctx.filterMap fun c => match c with
    | .premiseAt F s => if F.isLinear then some (F, s) else none
    | _ => none
  let off := ctxTermCeil ctx
  -- the two consumed facts must already share a metavariable at one argument position:
  -- the collision needs a common nonce, and this keeps the chain search off most nodes
  let args : GFactPattern Sig → List Sig.GTermPattern := fun F => match F with
    | .ProtoFact _ as => as
    | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  let sharesMeta := fun (F G : GFactPattern Sig) =>
    (List.zip (args F) (args G)).any fun (p, q) => match p, q with
      | .metaVar a, .metaVar b => a == b
      | _, _ => false
  let found := prems.filterMap fun (F, s) =>
    if prems.any (fun (G, t) => t ≠ s && G.sameHead F && sharesMeta F G) then
      (factChainToFr registry F off 8).map fun (mval, tail) =>
        let top := generalizeExcept ⟨mval⟩ off F
        ((mval, top), Reduction.consumerCollide (.metaVar ⟨mval⟩)
          (top :: buildChainF registry off top tail) off)
    else none
  (dedupFirst found).map (·.2)

/-- `splitEq a b` for two fresh-sorted metavariables of an equation the open comparison
cannot settle, not yet known equal or distinct: a binary counterpart of Tamarin's split on
the unifiers of an equation between terms over nonces (used when `splitAtoms` has too
many nonces).  Only an equation whose sides are fully resolved to fresh names qualifies,
so a split happens once both sides are known.  Skipped for constructor-structural
carriers (free, or destructor equations only), where equations decompose instead. -/
def splitEqMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if !registry.theory.openSubst || registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let neqs := negEqs ctx
  let decided := fun (a b : TermMetaId) =>
    decide (resolveN defs n (.metaVar a) = resolveN defs n (.metaVar b))
      || knownDistinct defs n neqs a b
  let pairs := (ctxEqPairs registry.theory ctx).flatMap fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    if openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || l'.freshCeil != 0 || r'.freshCeil != 0 then []
    else ms.flatMap fun a => (ms.filter (fun b => a.val < b.val && !decided a b)).map
      fun b => (a, b)
  pairs.eraseDups.map fun (a, b) => .splitEq a b

/-- The most nonces `splitAtoms` splits an equation on (its cases grow as the Bell numbers;
beyond this the binary `splitEq` takes over). -/
def maxSplitAtoms : Nat := 6

/-- `splitAtoms l r` for each equation of the context whose sides, after substituting the
definitions, are over fresh-sorted metavariables only (at most `maxSplitAtoms`) and still
differ under the open comparison. -/
def splitAtomsMoves (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  if !registry.theory.openSubst || registry.theory.constructorStructural then [] else
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let fresh := freshMetasR defs n ctx
  let eqs := (ctxEqPairs registry.theory ctx).filter fun (l, r) =>
    let l' := resolveN defs n l
    let r' := resolveN defs n r
    let ms := (l'.metas ++ r'.metas).eraseDups
    !(openEq registry.theory l' r' || !(ms.all (fresh.contains ·))
        || decide (maxSplitAtoms < ms.length) || l'.freshCeil != 0 || r'.freshCeil != 0)
  eqs.eraseDups.map fun (l, r) => .splitAtoms l r

/-- The **chase** moves, in priority order.  **The ranking is this
concatenation** — reorder the lines to experiment.  The saturation families
(`freshUnique`/`chainUnique`/`stepActionEq`/`decomposeTermEq`/
`rewriteObserved`) are NOT chase moves: applied blindly they feed each other
(each rewrite spawns new pair-equations spawning new rewrites), so they live
exclusively in the closing-suffix pipeline below, mirroring the hand plans'
discipline. -/
def chaseMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig) :=
  formulaMoves ctx memo
  ++ consumesMoves registry ctx
  ++ actionOriginMoves ctx
  -- under a carrier with equations the leaf closers substitute equations themselves, so a
  -- renaming copy of a fact would only be chased again
  ++ rewriteFactMoves ctx (renames := registry.theory.constructorStructural)
  ++ producerMoves registry refs ctx memo

/-! ## Driver -/

/-- Progress guard: at least one successor contributes a constraint not
already in the context.  Sound because every checker branch has the shape
`newStuff ++ ctx`. -/
def progresses (ctx : Ctx Sig) (ctxs : List (Ctx Sig)) : Bool :=
  ctxs.any fun c => (c.take (c.length - ctx.length)).any (· ∉ ctx)

/-- Apply each (single-case) move once, in order, keeping those the checker
accepts with progress.  Returns the final context and the applied moves. -/
def applyPhase (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (moves : List (Reduction Sig)) : Ctx Sig × List (Reduction Sig) :=
  moves.foldl (init := (ctx, [])) fun (cur, acc) r =>
    match checkReduction registry refs cur r with
    | some [next] => if progresses cur [next] then (next, acc ++ [r]) else (cur, acc)
    | _ => (cur, acc)

/-- Iterate a phase, recomputing its candidates each round (bounded by `fuel`).
Used for observation rewriting: a chain `Running(?10,?8) → Running(?0,?8) →
Running(?0,?1)` needs the once-rewritten observation as the next round's
candidate.  Termination is structural (`fuel`); the rewrites themselves are
oriented toward strictly lower metavariable ids, so a small fuel suffices. -/
def applyPhaseIter (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    (gen : Ctx Sig → List (Reduction Sig)) :
    Nat → Ctx Sig → Ctx Sig × List (Reduction Sig)
  | 0, ctx => (ctx, [])
  | fuel + 1, ctx =>
      match applyPhase registry refs ctx (gen ctx) with
      | (c, []) => (c, [])
      | (c, ms) =>
          let (c', ms') := applyPhaseIter registry refs gen fuel c
          (c', ms ++ ms')

/-! The closing-suffix pipeline: a reveal-escape chase followed by three
saturation phases.

Phase 0 (**reveal escape**) applies every *single-branch* producer move —
notably `psk → registerPsk`, which surfaces the second protocol registration
whose fresh premise `freshUnique` needs to collide with the antecedent's.
`applyPhase` keeps only single-successor moves, so branching producers
(`Out`, `KU`/`KD`) are skipped and this stays a linear, terminating pass over
finite protocol-fact producers.

Phases 1–3 then saturate the bookkeeping families — collisions first (adding
the `eqIdx` links), then step-action / term-equation decomposition (adding the
`eqTerm`s), then observation rewriting (toward antecedent metas).  Each phase's
candidates are computed once from its entry context, so rewritten copies can
never breed further saturation.  Commits only if the leaf closer fires at the end.
The syntactic closer is monotone in the context; the open-equality disjunct reads
definitions oldest first, so added constraints only add definitions, and the final check
suffices in practice (a miss only costs this shortcut, never soundness). -/

/-- Assemble a pruned linear chain from the applied suffix moves: walk them again,
stopping at the first context the leaf closer discharges.  If the syntactic closer
discharges it, branch pruning drops it and that reduce node carries **no** sub-plan (the
checker infers the closure); otherwise it carries one explicit `.close` leaf.
Kernel-reducible (structural). -/
def buildSuffixChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Ctx Sig → List (Reduction Sig) → Option (Plan Sig)
  | _, [] => none
  | ctx, r :: rest =>
    match checkReduction registry refs ctx r with
    | some [next] =>
        -- a branch the pruning closer discharges is dropped by `checkReductionPruned`;
        -- one only the full leaf closer discharges keeps an explicit leaf
        if checkCloserF registry.theory.freshSafe next .contra
            registry.theory.constructorStructural then some (.reduce r [])
        -- (the syntactic disjunct of `leafCloses` is false here, so this is the theory-aware
        -- rest; `leafCloses` is pinned to the checker's closer by the tripwire above)
        else if leafCloses registry next then
          some (.reduce r [.close .contra])
        else (buildSuffixChain registry refs next rest).map (fun p => .reduce r [p])
    | _ => none

def tryCloseSuffix (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) :
    Option (Plan Sig) :=
  let (ctx0, ms0) := applyPhase registry refs ctx (producerMoves registry refs ctx {})
  let (ctx1a, ms1a) := applyPhase registry refs ctx0
    (freshUniqueMovesE registry ctx0 ++ chainUniqueMoves registry ctx0
      ++ consumerCollideMoves registry ctx0)
  -- steps the collisions identified are merged: their recorded conclusions are one fact
  let (ctx1, ms1b) := applyPhase registry refs ctx1a (conclusionEqMoves ctx1a)
  let ms1 := ms1a ++ ms1b
  let (ctx2, ms2) := applyPhaseIter registry refs
    (fun c => stepActionEqMoves c ++ decomposeTermEqMoves c) 4 ctx1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (ctx3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry refs rewriteObservedMoves 4 ctx2 else (ctx2, [])
  if leafCloses registry ctx3 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then some (.close .contra)
    else buildSuffixChain registry refs ctx ms
  else none

/-! ## Search outcome

The search returns an actionable error rather than a bare failure: a stuck
node whose only remaining chase target is an **unabstracted attacker fact**
(a `KU`/`KD` with no source refinement) reports `missingSource F`, telling the
user exactly which pattern needs a refinement added to make progress. -/

inductive SearchError (Sig : GProtocolSignature) where
  /-- No refinement abstracts this attacker fact; add a source for it. -/
  | missingSource (F : GFactPattern Sig)
  /-- Search ran out of depth / applicable moves (no missing-source witness). -/
  | exhausted
  deriving Inhabited

/-- Prefer the actionable `missingSource` over `exhausted` when combining
sibling failures. -/
def SearchError.pick : SearchError Sig → SearchError Sig → SearchError Sig
  | .missingSource F, _ => .missingSource F
  | _, e => e

/-- Diagnose a stuck node: an attacker fact in the context with no refinement
is the actionable blocker; otherwise the branch is genuinely exhausted. -/
def stuckReason (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : SearchError Sig :=
  match (factInStateList ctx).find? fun (F, _) =>
      isAttackerFact F && !hasRefinement registry refs ctx F with
  | some (F, _) => .missingSource F
  | none => .exhausted

/-- Accepted chase moves at `ctx`: those `checkReduction` admits with
progress, paired with their successor contexts, in ranking order. -/
def acceptedMoves (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    List (Reduction Sig × List (Ctx Sig)) :=
  let accept := fun r =>
    match checkReductionPruned registry refs ctx r with
    | some [] => some (r, [])   -- every branch closes syntactically: an immediate win
    | some ctxs => if progresses ctx ctxs then some (r, ctxs) else none
    | none => none
  let all := (chaseMoves registry refs ctx memo).filterMap accept
  let wins := all.filter (·.2.isEmpty)
  if !wins.isEmpty then wins ++ all.filter (fun m => !m.2.isEmpty)
  else
    -- an equation fully resolved to nonces is split before chasing further facts: on all
    -- the ways to identify its nonces at once, or pairwise when it has too many
    let splits := match (splitAtomsMoves registry ctx).filterMap accept with
      | [] => (splitEqMoves registry ctx).filterMap accept
      | s => s
    splits ++ all

/-- Fold sibling branch results (AND): all must succeed; the first failure
propagates, preferring `missingSource`. -/
def combineBranches :
    List (Except (SearchError Sig) (Plan Sig)) → Except (SearchError Sig) (List (Plan Sig))
  | [] => .ok []
  | r :: rs =>
      match r, combineBranches rs with
      | .ok p, .ok ps => .ok (p :: ps)
      | .error e, .ok _ => .error e
      | .ok _, .error e => .error e
      | .error e, .error e' => .error (e.pick e')

/-- Backtracking driver: try every applicable chase move in ranking order,
preferring an actionable `missingSource` when all fail. -/
partial def goDFS (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Except (SearchError Sig) (Plan Sig)
  | 0, ctx, _ => .error (stuckReason registry refs ctx)
  | depth + 1, ctx, memo =>
    if leafCloses registry ctx then .ok (.close .contra)
    else match tryCloseSuffix registry refs ctx with
      | some suffix => .ok suffix
      | none =>
        let rec tryMoves :
            List (Reduction Sig × List (Ctx Sig)) → Except (SearchError Sig) (Plan Sig)
          | [] => .error (stuckReason registry refs ctx)
          | (r, ctxs) :: rest =>
              match combineBranches (ctxs.map fun c =>
                  goDFS registry refs depth c (Memo.update ctx memo r)) with
              | .ok subs => .ok (.reduce r subs)
              | .error e =>
                  match tryMoves rest with
                  | .ok p => .ok p
                  | .error e' => .error (e.pick e')
        tryMoves (acceptedMoves registry refs ctx memo)

/-! ## Kernel-reducible greedy — the `check?` engine -/

/-- `goGreedy` as a **total, fuel-structural** definition, so the whole search
kernel-reduces: `check?` evaluates it via `Kernel.whnf` on the reflected goal
context and hands the emitted plan straight to the verified checker.  The chain
search is fueled, so the full closing suffix — `chainUnique` collisions
included — is covered.  (Recursion through `List.map` on the structurally
smaller fuel: the same shape as the kernel-reducing fuel checkers.) -/
def goGreedyKernel (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Except (SearchError Sig) (Plan Sig)
  | fuel, ctx, memo =>
    if leafCloses registry ctx then .ok (.close .contra)
    else match tryCloseSuffix registry refs ctx with
      | some suffix => .ok suffix
      | none =>
        match fuel with
        | 0 => .error (stuckReason registry refs ctx)
        | fuel + 1 =>
          match acceptedMoves registry refs ctx memo with
          | [] => .error (stuckReason registry refs ctx)
          | (r, ctxs) :: _ =>
              (combineBranches (ctxs.map fun c =>
                goGreedyKernel registry refs fuel c (Memo.update ctx memo r))).map (.reduce r)

/-- Render a `goGreedyKernel` outcome (`""` = success).  `check?` evaluates this
through the **compiler** first — same code path as the kernel run, so a clean fast
error report with no divergence risk. -/
def synthOutcome (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) : String :=
  match goGreedyKernel registry refs fuel ctx {} with
  | .ok _ => ""
  | .error (.missingSource F) =>
      s!"no source refinement engages for the attacker fact {F} — add one (or extend the \
context so its guard fires) and pass it via `using`"
  | .error .exhausted =>
      s!"search exhausted at the fuel bound {fuel} — no accepted move at some node, or the \
bound ran out; raise it (`check? {fuel * 2}` / `check! {fuel * 2}`) or continue by hand"

/-- The synthesized plan as a **closed term** (a failed search degrades to a plan the
checker rejects, so `check!`'s acceptance proof fails cleanly rather than silently).
`check!` never evaluates this in the kernel: it appears symbolically in the proof term
and `native_decide` discharges its `checkPlan` acceptance with compiled code. -/
def synthPlan (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) : Plan Sig :=
  match goGreedyKernel registry refs fuel ctx {} with
  | .ok p => p
  | .error _ => .close .contra

/-- Synthesize a refutation plan for a seeded context: greedy pass first,
then iterative-deepening backtracking as fallback.  On failure returns the
most actionable reason (a missing source, if any). -/
def synthesize (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (seed : Ctx Sig)
    (maxDepth : Nat := 26) : Except (SearchError Sig) (Plan Sig) :=
  match goGreedyKernel registry refs maxDepth seed {} with
  | .ok plan => .ok plan
  | .error greedyErr =>
      match (List.range (maxDepth + 1)).findSome? fun d =>
          if d < 3 then none
          else match goDFS registry refs d seed {} with
            | .ok plan => some (.ok plan)
            | .error (.missingSource F) => some (.error (.missingSource F))
            | .error .exhausted => none with
      | some result => result
      | none => .error greedyErr

/-! ## Debug aids (test-file only) -/

mutual
/-- Node count of a plan. -/
def planSize : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planSizeList cases
def planSizeList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => planSize p + planSizeList ps
end

mutual
/-- Depth of a plan. -/
def planDepth : Plan Sig → Nat
  | .close _ => 1
  | .reduce _ cases => 1 + planDepthList cases
def planDepthList : List (Plan Sig) → Nat
  | [] => 0
  | p :: ps => max (planDepth p) (planDepthList ps)
end

/-- One-word tag per reduction, for compact plan rendering. -/
def reductionTag : Reduction Sig → String
  | .producer _ => "producer"
  | .consumes _ _ _ => "consumes"
  | .actionOrigin _ => "actionOrigin"
  | .freshUnique _ => "freshUnique"
  | .openExistsAction _ => "openExistsAction"
  | .decomposeFormula _ => "decomposeFormula"
  | .stepActionEq _ _ => "stepActionEq"
  | .rewriteObserved _ _ _ => "rewriteObserved"
  | .rewriteFact _ _ _ => "rewriteFact"
  | .decomposeTermEq _ _ => "decomposeTermEq"
  | .openExistsFormula _ => "openExistsFormula"
  | .chainUnique _ _ _ _ => "chainUnique"
  | .actionOriginAt _ _ => "actionOriginAt"
  | .splitEq _ _ => "splitEq"
  | .consumerCollide _ _ _ => "consumerCollide"
  | .splitAtoms _ _ => "splitAtoms"
  | .conclusionEq _ _ _ _ => "conclusionEq"

mutual
/-- Compact structural rendering: reduction tags with nested branch lists. -/
def planRender : Plan Sig → String
  | .close _ => "•"
  | .reduce r [sub] => s!"{reductionTag r} → {planRender sub}"
  | .reduce r cases => s!"{reductionTag r} [{planRenderList cases}]"
def planRenderList : List (Plan Sig) → String
  | [] => ""
  | [p] => planRender p
  | p :: ps => s!"{planRender p} | {planRenderList ps}"
end



/-! ## Certified synthesis: search in the elaborator, verify in the kernel

`check?` pays for synthesis twice over: the kernel evaluates every *candidate*
reduction the greedy search considers (≈13× the checker work of the plan it
finally emits), and it does so through `whnf`, where each intermediate context
is an allocated term.  `check!` avoids that by running the search compiled —
but it leaves the plan symbolic, so `native_decide` evaluates
`checkPlan … (synthPlan …)`, putting the *search itself* inside the trusted
evaluation.

Neither is necessary.  A plan is untrusted data: anything may produce it as
long as `checkPlan` verifies it, and computation performed during elaboration
leaves no trace in the proof term.  So the search can run compiled in the
elaborator and hand the kernel its result — costing no axiom at all.

The obstacle is reification: `Plan Sig` is signature-dependent, so a
meta-program cannot name its type statically, and protocol symbols have no
enumeration to print them from.  A **sketch** sidesteps both: it records only
the search's *choices* — the index of the move taken at each node — and is
signature-independent, so it evaluates and reifies as ordinary data.  The
kernel replays those choices (`materialize`) and checks the plan they build
(`checkPlan`), which is the same verified checker as always. -/

/-- The choices a greedy run made, with no reference to the signature: the
index (into `chaseMoves`) of the move taken at each node, or how the node
closed.  Untrusted — `checkSketchPlan` re-derives and verifies everything. -/
inductive Sketch where
  /-- The node closed syntactically (`contra`). -/
  | close
  /-- The node closed through the saturation suffix. -/
  | suffix
  /-- Take move `move` of `chaseMoves`, then continue with one sub-sketch per
  surviving branch. -/
  | node (move : Nat) (subs : List Sketch)
  deriving Inhabited, Repr

/-- The first move `chaseMoves` offers that the checker accepts with progress,
as an index into that list, with `acceptedMoves`' winners-first ranking (a move whose
branches all close is taken before one that merely progresses).  It does not propose the
nonce splits (`splitAtoms`, `splitEq`) that `acceptedMoves` puts next, so it can differ
from it where an equation over nonces is pending; nothing calls it at present. -/
def firstAcceptedIdx (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (memo : Memo Sig) :
    Option (Nat × Reduction Sig × List (Ctx Sig)) :=
  let scored := (chaseMoves registry refs ctx memo).zipIdx.filterMap fun (r, i) =>
    match checkReductionPruned registry refs ctx r with
    | some [] => some (i, r, ([] : List (Ctx Sig)))
    | some ctxs => if progresses ctx ctxs then some (i, r, ctxs) else none
    | none => none
  match scored.find? fun (_, _, ctxs) => ctxs.isEmpty with
  | some win => some win
  | none => scored.head?

/-- Greedy search recording only its choices.  Mirrors `goGreedyKernel`, but is
meant to run **compiled**, in the elaborator. -/
def synthSketch (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Option Sketch
  | fuel, ctx, memo =>
    if leafCloses registry ctx then some .close
    else match tryCloseSuffix registry refs ctx with
      | some _ => some .suffix
      | none =>
        match fuel with
        | 0 => none
        | fuel + 1 =>
          match firstAcceptedIdx registry refs ctx memo with
          | none => none
          | some (i, r, ctxs) =>
              let memo' := Memo.update ctx memo r
              let subs := ctxs.map fun c => synthSketch registry refs fuel c memo'
              if subs.all Option.isSome then
                some (.node i (subs.filterMap id))
              else none

/-- Rebuild the plan a sketch describes.  Untrusted: every reduction it selects
is re-checked by `checkPlan`, and a sketch that does not describe a plan at all
yields `none` (hence `false`). -/
def materialize (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Sketch → Option (Plan Sig)
  | _, _, _, .close => some (.close .contra)
  | _, ctx, _, .suffix => tryCloseSuffix registry refs ctx
  | 0, _, _, .node _ _ => none
  | fuel + 1, ctx, memo, .node i subs =>
      match (chaseMoves registry refs ctx memo)[i]? with
      | none => none
      | some r =>
        match checkReductionPruned registry refs ctx r with
        | none => none
        | some ctxs =>
          if ctxs.length = subs.length then
            let memo' := Memo.update ctx memo r
            let plans := (ctxs.zip subs).map fun (c, s) => materialize registry refs fuel c memo' s
            if plans.all Option.isSome then some (.reduce r (plans.filterMap id)) else none
          else none

/-- Replay a sketch and check the plan it describes.  This is `checkPlan`
composed with an untrusted reconstruction, so its soundness is `checkPlan`'s. -/
def checkSketchPlan (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig)
    (sk : Sketch) : Bool :=
  match materialize registry refs fuel ctx {} sk with
  | some plan => checkPlan registry refs ctx plan
  | none => false

theorem checkSketchPlan_sound (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry))
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (fuel : Nat) (ctx : Ctx Sig) (sk : Sketch)
    (h : checkSketchPlan registry refs fuel ctx sk = true) :
    CtxRealized registry dt ctx → False := by
  unfold checkSketchPlan at h
  split at h
  · exact checkPlan_sound registry refs htr hfu _ ctx h
  · exact absurd h (by simp)



/-! ## Emitting a minimal plan

The greedy driver commits to the first applicable move at every node, and the
closing suffix applies every saturation move that sticks.  Both overshoot: on
nonce secrecy the plan comes out at 217 nodes where 61 suffice, and the kernel's
cost grows steeply with plan length.  Rather than shrink the result afterwards,
the two places that *create* the slack decide it as they build:

* a step whose continuation already checks without it is not emitted at all —
  at any position in a chain, tail first, so dropping one exposes the next
  (`minimizeChain`);
* the greedy driver applies that to every node as it returns, and because
  children are finished first a single bottom-up pass reaches the fixpoint
  (`goGreedyMin`).

Measured on this corpus: nonce secrecy 217 nodes → 61, injective agreement
51 → 24 (the hand-written plan has 27 nodes), which is exactly what a separate
post-hoc minimizer finds — but produced directly, in one pass.

Both tests are the *verified* checker run on the candidate, so this is choice,
not trust: whatever is emitted is checked again.  These live apart from
`goGreedyKernel`, which `check?` reduces **in the kernel** and must stay as lean
as possible. -/

/-- Drop every step a linear chain does not need — at any position, not just at
the head: the tail is minimized first, then this step is tested against the
minimized tail.  The tail is not minimized again once the step is dropped: a tail
step needed with the step's constraints present is still needed without them (the
checker only accepts more with more constraints), so that pass would find nothing,
and repeating it after each drop made the cost grow with every dropped step.
(`goGreedyMin` applies `dropStep` at every node; a suffix chain is assembled by
`buildSuffixChain` and needs this.) -/
partial def minimizeChain (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Plan Sig → Plan Sig
  | .reduce r [sub] =>
      match checkReductionPruned registry refs ctx r with
      | some [next] =>
          let sub' := minimizeChain registry refs next sub
          if checkPlan registry refs ctx sub' then sub' else .reduce r [sub']
      | _ => .reduce r [sub]
  | p => p

/-- `tryCloseSuffix`, emitting only the moves the closure needs. -/
def tryCloseSuffixMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Option (Plan Sig) :=
  let (ctx0, ms0) := applyPhase registry refs ctx (producerMoves registry refs ctx {})
  let (ctx1a, ms1a) := applyPhase registry refs ctx0
    (freshUniqueMovesE registry ctx0 ++ chainUniqueMoves registry ctx0
      ++ consumerCollideMoves registry ctx0)
  -- steps the collisions identified are merged: their recorded conclusions are one fact
  let (ctx1, ms1b) := applyPhase registry refs ctx1a (conclusionEqMoves ctx1a)
  let ms1 := ms1a ++ ms1b
  let (ctx2, ms2) := applyPhaseIter registry refs
    (fun c => stepActionEqMoves c ++ decomposeTermEqMoves c) 4 ctx1
  -- under a carrier with equations the leaf closers compare actions after substituting the
  -- definitions, so renaming observations along equations adds nothing
  let (ctx3, ms3) := if registry.theory.constructorStructural
    then applyPhaseIter registry refs rewriteObservedMoves 4 ctx2 else (ctx2, [])
  if leafCloses registry ctx3 then
    let ms := ms0 ++ ms1 ++ ms2 ++ ms3
    if ms.isEmpty then some (.close .contra)
    else (buildSuffixChain registry refs ctx ms).map (minimizeChain registry refs ctx)
  else none

/-- Drop a single-branch step whose continuation checks without it.  One test per node:
the continuation is already minimal where it stands, so re-minimizing it here (as
`minimizeChain` does for a closing suffix) would re-check the same subtree once per
ancestor, which on a deep plan costs more than the search. -/
def dropStep (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Plan Sig → Plan Sig
  | .reduce r [sub] => if checkPlan registry refs ctx sub then sub else .reduce r [sub]
  | p => p

/-- The greedy search, emitting a minimal plan: same choices as
`goGreedyKernel`, but steps its own continuation does not need are dropped as
the node returns. -/
partial def goGreedyMin (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) :
    Nat → Ctx Sig → Memo Sig → Except (SearchError Sig) (Plan Sig)
  | fuel, ctx, memo =>
    if leafCloses registry ctx then .ok (.close .contra)
    else match tryCloseSuffixMin registry refs ctx with
      | some suffix => .ok suffix
      | none =>
        match fuel with
        | 0 => .error (stuckReason registry refs ctx)
        | fuel + 1 =>
          match acceptedMoves registry refs ctx memo with
          | [] => .error (stuckReason registry refs ctx)
          | (r, ctxs) :: _ =>
            match combineBranches (ctxs.map fun c =>
                goGreedyMin registry refs fuel c (Memo.update ctx memo r)) with
            | .error e => .error e
            | .ok subs => .ok (dropStep registry refs ctx (.reduce r subs))

/-- The plan `certify` transports out of the kernel's world: synthesized
minimal, encoded, and re-checked on the other side. -/
def synthPlanData (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) :
    Option Checker.PlanD :=
  match goGreedyMin registry refs fuel ctx {} with
  | .ok plan => Checker.encodePlan registry plan
  | .error _ => none

end TamaleanCore.Refutation.Search
