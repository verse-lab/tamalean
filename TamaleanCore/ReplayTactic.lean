import TamaleanCore.Refutation
import TamaleanCore.ConsumeBridge
import TamaleanCore.Freshness
import TamaleanCore.DSL
import TamaleanCore.CheckerTactic
import TamaleanCore.Checker
import TamaleanCore.Origination

/-!
# `replay`: a Plan-value-driven refutation checker (Phase B)

`replay planTerm` proves a `tamarinProperty` goal by *interpreting* a refutation
`Plan` value (the one a solver would emit) into a kernel-checked proof.  The plan
term is untrusted scaffolding; soundness comes entirely from the verified
reduction/closer lemmas it dispatches to.

## General structure

The interpreter is **recursive over the `Plan` tree** and supports arbitrary
(including non-linear / branching) shapes:

* `replayPlan` walks the tree: a `reduce r cases` node applies reduction `r`
  (`applyReduction`), which returns one *branch* `(subgoal, context)` per case it
  produces; the branches are zipped against the plan's `cases` list and recursed.
  A `close c` leaf dispatches to `closeWith`.
* `applyReduction` dispatches per reduction kind; `closeWith` per closer.

A reduction that case-splits (e.g. `producer`/`actionOrigin` over the source
rules) returns one branch per case — the plan must carry exactly that many
sub-plans, or replay errors with a count mismatch.

## What is implemented

* The **linear collision class** — `consumes` (the `actionConsumesFactU_sound`
  bridge), `freshUnique` (`fresh_consumed_unique`), and the `contra` closer over a
  surfaced `#i = #j`.
* The **reachability class** — `actionOrigin` (`actionAtIdx_origin`, then a
  registry case-split discharging clashing rules via `not_emitter_of_clash`) and
  `producer` (`fact_origin`, with clashes discharged via `not_producer_of_clash`),
  bottoming at a `contra` leaf that exhibits the existential witness the surviving
  producer branch emitted.  The registry case-split is protocol-agnostic: the rules
  list is reduced to a literal and split with `List.mem_cons`, and each rule's clash
  is `decide`d on the concrete literal.

Truly unsupported reductions/closers still `throwError` (no `sorry`).
-/

/-! The theory-aware action→premise bridges `actionConsumes_premiseCS` /
`actionConsumesFactCS_sound` — the `consumes` reduction's verified primitive for a
carrier that folds a model's `equations:` into itself — live in `RefutationChecker`,
beside the `sharpActionGate` lemmas they are proved from. -/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore
open Lean Lean.Meta Lean.Elab.Tactic Lean.Elab.Term

/-- The threaded environment for a replay: the fixed signature/registry/valuation
and trace-validity hypotheses, the antecedent observation hypotheses, and the
facts surfaced so far by reductions.

## Why a side-channel struct rather than the proof context

A surfaced fact could either be `assert`ed as a real hypothesis in the goal
context (matching the framework's "constraints = Lean hypotheses" view) or
threaded here as an `Expr`.  The two have a genuine trade-off, and this checker
deliberately uses **both**, keyed on *who consumes the fact*:

* **Consumed by the generic `contra` closer** (`simp_all`/`omega`/`assumption`,
  which read the local context) ⟹ the fact **must** be a real hypothesis, so it
  is `note`d into the goal (e.g. `freshUnique`'s surfaced `#i = #j`).
* **Consumed by a specific downstream reduction** ⟹ thread it here as an `Expr`
  (e.g. a `consumes` membership, read by `freshUnique` via `consumed`).  This is
  **deterministic** and avoids the drawbacks of context-only storage: name-based
  retrieval fights tactic hygiene (cf. the `hReplay*` `mkIdent` names used for the
  reachability reductions), type-based retrieval is ambiguous when several
  hypotheses match (e.g. *which* two `Fr _` facts feed `freshUnique`?), and every
  `assert` churns a new goal `MVarId` even for reductions that otherwise leave the
  goal untouched.

### How each field relates to the proof context

* **Cached context hypotheses** — `htr` and `hfu` *are* local hypotheses; the
  struct just holds `.fvar` references to them, to avoid re-scanning the context
  at every reduction.
* **Derived-from-context cache** — `registry` and `tsig` are not hypotheses but
  are read off `htr`'s type; cached for the same reason.
* **Synthesised, in no context** — `qv` is built by the tactic and lives only
  here (never asserted).
* **Threaded surfaced facts** — `obs`, `consumed`, `witness` hold `Expr`s the
  tactic constructed (antecedent projections / reduction outputs) that are *not*
  asserted as hypotheses.

So this struct is not "duplicated context": only `htr`/`hfu` (and the `registry`/
`tsig` derived from them) mirror the context, as a deliberate cache.

### Which fields *could* be pushed to the context

The threaded surfaced facts are the candidates — `obs` (leave the antecedent
conjunction unsplit / `note` each conjunct), `consumed` (`note` each membership),
and `witness` (`note` the producer's emitted action).  Doing so would shrink this
struct toward just `{registry, tsig, qv, htr, hfu}` and match the framework's
"constraints = hypotheses" view — at the cost of the drawbacks above (hygiene-
fragile name retrieval, ambiguous type retrieval, goal churn).  `qv` cannot
meaningfully move (it is a synthesised term, not a fact); `htr`/`hfu` are already
in the context.  We keep `consumed`/`witness` threaded precisely *because* their
consumers are specific reductions, not the context-reading closer. -/
private structure ReplayCtx where
  /-- *Derived-from-context cache.*  The protocol's `GRuleRegistry` term, read off
  the `DetailedTraces` hypothesis's type.  Cached so every reduction lemma can be
  applied without re-deriving it from the goal. -/
  registry : Expr
  /-- Proof that the registry theory is syntactic.  The legacy `replay`
  interpreter recovers valuations by first-order pattern matching, so unlike
  the structural checker it is intentionally available only for theories
  whose normalizer is the identity. -/
  hsyn : Expr
  /-- *Derived-from-context cache.*  The term signature
  (`GProtocolSignature.toGTermSignature sig`), needed to quote patterns and build
  `qv`. -/
  tsig : Expr
  /-- *Synthesised, in no context.*  The recovered term valuation — a synthesised
  `fun id => [..].getD id.val _` lambda under which each plan pattern evaluates to
  its observed action/fact.  The tactic constructs it from the pattern↔observation
  matches and threads it as a closed term; it is never asserted. -/
  qv : Expr
  /-- *Cached context hypothesis.*  The `registry.DetailedTraces dt` hypothesis (an
  `.fvar` reference into the local context), threaded as the trace-validity premise
  of every reduction. -/
  htr : Expr
  /-- *Cached context hypothesis.*  The `dt.FreshUnique` hypothesis (an `.fvar`
  reference), required by `fresh_consumed_unique`. -/
  hfu : Expr
  /-- *Threaded surfaced fact.*  Antecedent observation
  hypotheses (the conjuncts of the antecedent), materialised as
  `And.left`/`And.right` projection terms of the single introduced antecedent
  hypothesis. -/
  obs : Array Expr
  /-- *Threaded surfaced fact.*  Facts surfaced by `consumes`
  reductions: `(membership proof, originating observation)`, read by `freshUnique`.
  Threaded rather than asserted because its consumer is a specific reduction, not
  the context-reading `contra` closer. -/
  consumed : Array (Expr × Expr)
  /-- *Threaded surfaced fact.*  An existential witness
  `dt.actionAtIdx (C.eval _) j` surfaced by a surviving `producer` branch (its
  producing step also *emitted* the consequent action); the `contra` closer
  exhibits it for a reachability `∃ j, …@j` goal. -/
  witness : Option Expr := none

private theorem syntacticMatching_of_theory_eq {Sig : GProtocolSignature}
    {T U : GTheory Sig} (h : T = U) (hsyn : U.syntacticMatching = true) :
    T.syntacticMatching = true := by
  simpa [h] using hsyn

-- ----------------------------------------------------------------------------
-- Plan-term reading helpers
-- ----------------------------------------------------------------------------

/-- Destructure a concrete `List` literal `Expr` into its element `Expr`s. -/
partial def getListExprs (e : Expr) : MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.cons, #[_, a, tl]) => return #[a] ++ (← getListExprs tl)
  | (``List.nil, _) => return #[]
  | _ => throwError "replay: expected a concrete list{indentExpr e}"

/-- Pre-order collect the *observation* action patterns of a plan — the `A` of
each `consumes` and `actionOrigin` reduction.  These are matched against the
antecedent conjuncts to recover the valuation `qv`. -/
partial def collectObsPatterns (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``Refutation.Plan.reduce, args) =>
    let r ← whnf args[args.size - 2]!
    let cases := args[args.size - 1]!
    let acc ← match r.getAppFnArgs with
      | (``Refutation.Reduction.consumes, ra) =>
        pure (acc.push (← reduce ra[ra.size - 3]!))
      | (``Refutation.Reduction.actionOrigin, ra) =>
        pure (acc.push (← reduce ra[ra.size - 1]!))
      | _ => pure acc
    let mut acc := acc
    for s in ← getListExprs cases do
      acc ← collectObsPatterns s acc
    return acc
  | _ => return acc

/-- Read `(trace, action, index)` from either a registry-aware property query
or the legacy raw detailed-trace occurrence. -/
private def actionAtIdxParts (e : Expr) : MetaM (Expr × Expr × Expr) := do
  let parse (e : Expr) : Option (Expr × Expr × Expr) :=
    match e.getAppFnArgs with
    | (``GRuleRegistry.actionAtIdx, args) =>
        some (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
    | (``GDetailedTrace.actionAtIdx, args) =>
        some (args[args.size - 3]!, args[args.size - 2]!, args[args.size - 1]!)
    | _ => none
  match parse e with
  | some parts => pure parts
  | none =>
      match parse (← whnfR e) with
      | some parts => pure parts
      | none => throwError "replay: expected an action occurrence{indentExpr e}"

/-- Lower a registry-aware occurrence to the raw trace occurrence expected by
the legacy replay lemmas.  Replay has already established `syntacticMatching`.
-/
private def rawObservation (ctx : ReplayCtx) (dt action index proof : Expr) : MetaM Expr := do
  match (← inferType proof).getAppFnArgs.1 with
  | ``GDetailedTrace.actionAtIdx => pure proof
  | ``GRuleRegistry.actionAtIdx =>
      -- `dt` is implicit in the bridge theorem and cannot be inferred from its
      -- explicit arguments.  Apply every binder explicitly so no trace (or
      -- signature) metavariable can escape the application builder.
      let sig := (← whnf (← inferType ctx.registry)).getAppArgs.back!
      let bridge := mkAppN (mkConst ``GRuleRegistry.actionAtIdx_iff_of_syntacticMatching)
        #[sig, ctx.registry, ctx.hsyn, dt, action, index]
      mkAppM ``Iff.mp #[bridge, proof]
  | _ => throwError "replay: expected an action occurrence{indentExpr (← inferType proof)}"

-- ----------------------------------------------------------------------------
-- Valuation recovery (match plan patterns against the observed actions)
-- ----------------------------------------------------------------------------

/-- Match a (reduced) `GTermPattern` `Expr` against a concrete `GTerm`, collecting
the bindings `metaId ↦ term` it induces.  Recurses through `func` patterns (e.g.
the nested `⟨⟨I,R⟩,n⟩` pairs of the `Running` query) so the metas buried inside
structured arguments are recovered. -/
private partial def collectTermBinds (pat term : Expr) : MetaM (Array (Nat × Expr)) := do
  match (← whnf pat).getAppFnArgs with
  | (``GTermPattern.metaVar, args) =>
    let idExpr ← whnf args[args.size - 1]!
    let valExpr := idExpr.getAppArgs.back!
    match ← Lean.Meta.getNatValue? (← whnf valExpr) with
    | some k => return #[(k, term)]
    | none => throwError "replay: non-literal meta index{indentExpr idExpr}"
  | (``GTermPattern.func, pargs) =>
    -- `func f argPats` against `GTerm.func f args`: recurse element-wise
    let argPats ← getListExprs pargs.back!
    match (← whnf term).getAppFnArgs with
    | (``GTerm.func, targs) =>
      let args ← getListExprs targs.back!
      let mut acc : Array (Nat × Expr) := #[]
      for p in argPats, t in args do
        acc := acc ++ (← collectTermBinds p t)
      return acc
    | _ => return #[]
  | _ => return #[]

/-- Match a (reduced) `GActionPattern` `Expr` against a concrete `GAction`,
collecting the `metaId ↦ term` bindings from the argument lists. -/
def collectActionBinds (pat observed : Expr) : MetaM (Array (Nat × Expr)) := do
  let pats ← getListExprs (← whnf pat).getAppArgs.back!
  let terms ← getListExprs (← whnfR observed).getAppArgs.back!
  let mut acc : Array (Nat × Expr) := #[]
  for p in pats, t in terms do
    acc := acc ++ (← collectTermBinds p t)
  return acc

/-- Build `qv := fun id => [t₀, t₁, …].getD id.val (.const "")` from a binding map. -/
def buildReplayQv (tsig : Expr) (binds : Array (Nat × Expr)) : MetaM Expr := do
  let dflt ← mkAppOptM ``GTerm.const #[some tsig, some (mkStrLit "")]
  let size := binds.foldl (fun m (k, _) => max m (k + 1)) 0
  let mut elems : Array Expr := Array.replicate size dflt
  for (k, t) in binds do
    elems := elems.set! k t
  let valList ← mkListLit (← mkAppM ``GTerm #[tsig]) elems.toList
  withLocalDeclD `id (mkConst ``TermMetaId) fun idVar => do
    let idVal ← mkAppM ``TermMetaId.val #[idVar]
    mkLambdaFVars #[idVar] (← mkAppM ``List.getD #[valList, idVal, dflt])

-- ----------------------------------------------------------------------------
-- Context / hypothesis plumbing
-- ----------------------------------------------------------------------------

/-- Split a (right-nested) conjunction `h` into its `n` leaf conjuncts. -/
def splitAnd (g : MVarId) (h : Expr) : Nat → MetaM (Array Expr)
  | 0 => return #[]
  | 1 => return #[h]
  | n + 1 => g.withContext do
    let l ← mkAppM ``And.left #[h]
    let r ← mkAppM ``And.right #[h]
    return #[l] ++ (← splitAnd g r n)

/-- Rewrite the type of `h` along `heq : lhs = rhs`, returning a proof of the
rewritten type. -/
def rewriteWith (g : MVarId) (h heq : Expr) : MetaM Expr := g.withContext do
  let r ← g.rewrite (← inferType h) heq
  mkAppM ``Eq.mp #[r.eqProof, h]

/-- Build the (open) rewrite equation `GFactPattern.eval_freshVal hfresh`, leaving
`qv`/`val` as metavariables for `rewrite` to unify against the hypothesis. -/
private partial def mkEvalFreshValEq (hfresh : Expr) : MetaM Expr := do
  let lemmaConst ← mkConstWithFreshMVarLevels ``GFactPattern.eval_freshVal
  go lemmaConst (← inferType lemmaConst)
where
  go (applied ty : Expr) : MetaM Expr := do
    match ← whnf ty with
    | .forallE _ dom body bi =>
      if bi.isExplicit then return mkApp applied hfresh
      else
        let mvar ← mkFreshExprMVar dom
        go (mkApp applied mvar) (body.instantiate1 mvar)
    | _ => return applied

/-- Elaborate the `.1` projection of `e` (for `e : ∃ h : i < n, …`, the bound). -/
private def elabProj1 (e : Expr) : TermElabM Expr := do
  let stx ← Lean.PrettyPrinter.delab e
  Lean.Elab.Term.elabTermAndSynthesize (← `($stx |>.1)) none

-- ----------------------------------------------------------------------------
-- Origin reductions (`actionOrigin` / `producer`): registry case-split helpers
-- ----------------------------------------------------------------------------

/-- Add `hRulesEq : registry.rules = <concrete literal list>` (a `rfl`, since the
registry reduces to a literal) to `g`, returning the new goal, the equation's
`FVarId`, and the number of registry rules.  Rewriting a membership along this
equation exposes the cons-structure to `simp only [List.mem_cons, …]` without any
protocol-specific `registry`/`protocolRules` unfolding. -/
private def injectRulesEq (g : MVarId) (registry : Expr) :
    MetaM (MVarId × FVarId × Nat) := g.withContext do
  let rulesE ← mkAppM ``GRuleRegistry.rules #[registry]
  let lit ← withTransparency .all <| reduce rulesE
  let n := (← getListExprs lit).size
  let pf ← mkExpectedTypeHint (← mkEqRefl rulesE) (← mkEq rulesE lit)
  let (fv, g') ← g.note `hRulesEq pf
  return (g', fv, n)

/-- Fully split an `Or`-chain hypothesis `hOr` (here the registry membership turned
into `lawfulRule = r₀ ∨ lawfulRule = r₁ ∨ …`) into one goal per disjunct, each with
the corresponding equality hypothesis (named `hRuleEq`) in scope. -/
private partial def splitOrHyp (g : MVarId) (hOr : FVarId) :
    MetaM (Array (MVarId × FVarId)) := g.withContext do
  let ty ← whnf (← hOr.getType)
  if ty.isAppOfArity ``Or 2 then
    let subgoals ← g.cases hOr
    let mut acc : Array (MVarId × FVarId) := #[]
    for sg in subgoals do
      -- each branch reintroduced the disjunct under a fresh fvar
      let fv := sg.fields[0]!.fvarId!
      acc := acc ++ (← splitOrHyp sg.mvarId fv)
    return acc
  else
    return #[(g, hOr)]

-- ----------------------------------------------------------------------------
-- Reduction implementations
-- ----------------------------------------------------------------------------

/-- `consumes a l off`: find the antecedent observation whose action is `a.eval qv`,
apply the `actionConsumesFactU_sound` bridge, and lower the result to `l.eval qv`
via `eval_freshVal`.  Returns `(membership proof, the matched observation)`. -/
private def buildConsume (ctx : ReplayCtx) (g : MVarId) (a l off hObs : Expr) :
    MetaM Expr := g.withContext do
  let aEval ← mkAppM ``GActionPattern.eval #[a, ctx.qv]
  let (dt, observed, index) ← actionAtIdxParts (← inferType hObs)
  let aEqGoal ← mkFreshExprMVar (← mkEq aEval observed)
  let (aEqRemaining, _) ← Lean.Elab.runTactic aEqGoal.mvarId!
    (← `(tactic| simp [GActionPattern.eval, GTermPattern.eval, List.getD]))
  unless aEqRemaining.isEmpty do
    throwError "replay: `consumes` action pattern does not match this observation"
  let rewritten ← rewriteWith g hObs (← mkAppM ``Eq.symm #[aEqGoal])
  let rewritten ← rawObservation ctx dt aEval index rewritten
  withOptions (·.setNat ``maxRecDepth 8000) do
    let hoff ← mkDecideProof (← mkAppM ``LE.le
      #[← mkAppM ``metaCeil #[← mkAppM ``GActionPattern.metas #[a]], off])
    let hlin ← mkDecideProof (← mkEq (← mkAppM ``GFactPattern.isLinear #[l])
      (mkConst ``Bool.true))
    let hchk ← mkDecideProof (← mkEq
      (← mkAppM ``actionConsumesFactCheckU #[ctx.registry, a, l, off]) (mkConst ``Bool.true))
    let consumed ← mkAppM ``actionConsumesFactU_sound
      #[ctx.registry, hoff, hlin, hchk, ctx.htr, ctx.qv, rewritten]
    let hfresh ← mkDecideProof (← mkAppM ``LE.le
      #[← mkAppM ``metaCeil #[← mkAppM ``GFactPattern.metas #[l]], off])
    rewriteWith g consumed (← mkEvalFreshValEq hfresh)

/-- Apply a `consumes a l off` reduction: locate the matching observation and
surface the membership into the context.  One branch (no goal change). -/
private def applyConsumes (ctx : ReplayCtx) (g : MVarId) (a l off : Expr) :
    TacticM (MVarId × ReplayCtx) := do
  for hObs in ctx.obs do
    match ← (try pure (some (← buildConsume ctx g a l off hObs)) catch _ => pure none) with
    -- THREADED, not asserted: this membership's consumer is a specific reduction
    -- (`freshUnique`, via `consumed`), not the context-reading closer — see `ReplayCtx`.
    | some mem => return (g, { ctx with consumed := ctx.consumed.push (mem, hObs) })
    | none => pure ()
  throwError "replay: no antecedent observation matches the `consumes` action pattern"

/-- Apply a `freshUnique` reduction: the two surfaced `consumes` facts share the
fresh term, so `fresh_consumed_unique` makes their steps coincide; surface the
resulting `#i = #j` equality into the goal context.  One branch. -/
private def applyFreshUnique (ctx : ReplayCtx) (g : MVarId) :
    TacticM (MVarId × ReplayCtx) := g.withContext do
  unless ctx.consumed.size == 2 do
    throwError "replay: `freshUnique` expects exactly two surfaced `consumes` facts \
      (got {ctx.consumed.size})"
  let (hci, hObsI) := ctx.consumed[0]!
  let (hcj, hObsJ) := ctx.consumed[1]!
  withOptions (·.setNat ``maxRecDepth 8000) do
    let hwf ← mkAppM ``GRuleRegistry.frFromFresh_of_B
      #[← mkDecideProof (← mkEq (← mkAppM ``GRuleRegistry.frFromFreshB #[ctx.registry])
        (mkConst ``Bool.true))]
    let hiLt ← elabProj1 hObsI
    let hjLt ← elabProj1 hObsJ
    let eqProof ← mkAppM ``fresh_consumed_unique #[hwf, ctx.htr, ctx.hfu, hiLt, hjLt, hci, hcj]
    -- ASSERTED, not threaded: this `#i = #j` is consumed by the generic `contra`
    -- closer (`omega`/`simp_all`), which reads the local context — see `ReplayCtx`.
    let (_, g') ← g.note `heq eqProof
    return (g', ctx)

/-- Try to build `hAeq : A.eval qv = observed` for the observation `hObs`.
Return `none` when the action pattern does not match; once it does match, errors
while lowering a registry-aware occurrence are kept visible to the caller. -/
private def matchObs (ctx : ReplayCtx) (g : MVarId) (a hObs : Expr) :
    MetaM (Option (Expr × Expr)) := g.withContext do
  let aEval ← mkAppM ``GActionPattern.eval #[a, ctx.qv]
  let (dt, observed, index) ← actionAtIdxParts (← inferType hObs)
  let aEqGoal ← mkFreshExprMVar (← mkEq aEval observed)
  let (rem, _) ← Lean.Elab.runTactic aEqGoal.mvarId!
    (← `(tactic| simp [GActionPattern.eval, GTermPattern.eval, List.getD]))
  unless rem.isEmpty do return none
  -- `hObs : dt.actionAtIdx observed i`  ↦  `dt.actionAtIdx (A.eval qv) i`
  let rewritten ← rewriteWith g hObs (← mkAppM ``Eq.symm #[aEqGoal])
  let rewritten ← rawObservation ctx dt aEval index rewritten
  let registryTheory ← mkAppM ``GRuleRegistry.theory #[ctx.registry]
  let hEvalT ← mkAppM ``GActionPattern.evalT_eq_eval_of_syntacticMatching
    #[registryTheory, ctx.hsyn, a, ctx.qv]
  let rewrittenT ← rewriteWith g rewritten (← mkAppM ``Eq.symm #[hEvalT])
  return some (rewrittenT, aEqGoal)

/-- Find the named local hypothesis `n` in goal `g`. -/
private def findHyp (g : MVarId) (n : Name) : MetaM FVarId := g.withContext do
  let some d := (← getLCtx).findFromUserName? n
    | throwError "replay: expected a hypothesis named `{n}`"
  return d.fvarId

/-- Run a single-tactic syntax on `g`, returning the (unique) resulting goal. -/
private def run1 (g : MVarId) (t : TSyntax `tactic) : TacticM MVarId := do
  let (gs, _) ← Lean.Elab.runTactic g t
  let some g' := gs[0]?
    | throwError "replay: a setup tactic closed the goal unexpectedly{indentD t}"
  return g'

/-- Try to discharge goal `g` by a clash rule-out.  `hIdx`/`hMem` name the index
bound and the membership (`Q.eval qv ∈ dt[i].label` or `F.eval qv ∈ dt[k].concl`),
`hEq` the rule-equality `dt[i].lawfulRule = rₖ`, `q` the query pattern, `field` the
rule projection (`actions`/`conclusions`) and `lemma_` the rule-out lemma
(`not_emitter_of_clash`/`not_producer_of_clash`).  Returns whether it succeeded
(the rule clashes, so this branch is impossible). -/
private def dischargeClash (ctx : ReplayCtx) (g : MVarId)
    (hIdx hMem hEq : Name) (q : Expr)
    (field lemma_ : Name) : TacticM Bool := g.withContext do
  try
    let hEqFv ← findHyp g hEq
    let clashFn ← match field with
      | ``GProtocolRule.actions => pure ``GTheory.clashAction
      | _ => pure ``GTheory.clashFact
    let registryTheory ← mkAppM ``GRuleRegistry.theory #[ctx.registry]
    -- the clash hypothesis the rule-out lemma needs:
    -- `dt[i].lawfulRule.rule.<field>.all (· clash q) = true`
    let qTy ← inferType q
    let pred ← withLocalDeclD `p qTy fun p => do
      mkLambdaFVars #[p] (← mkAppM clashFn #[registryTheory, p, q])
    let rK := (← whnf (← hEqFv.getType)).getAppArgs[2]!         -- the rule literal
    let dtRule := (← whnf (← hEqFv.getType)).getAppArgs[1]!     -- `dt[i].lawfulRule`
    -- decide the clash on the concrete literal first; only discharge if it holds
    let litPats ← mkAppM field #[← mkAppM ``GLawfulProtocolRule.rule #[rK]]
    let litClash ← whnf (← mkAppM ``List.all #[litPats, pred])
    unless litClash.isConstOf ``Bool.true do return false
    let stepArgs := dtRule.getAppArgs
    let step := stepArgs[stepArgs.size - 1]!
    let stepTheory ← mkAppM ``GStep.theory #[step]
    let stepPred ← withLocalDeclD `p qTy fun p => do
      mkLambdaFVars #[p] (← mkAppM clashFn #[stepTheory, p, q])
    let pats ← mkAppM field #[← mkAppM ``GLawfulProtocolRule.rule #[dtRule]]
    let clashTy ← mkEq (← mkAppM ``List.all #[pats, stepPred])
      (mkConst ``Bool.true)
    let hclashMv ← mkFreshExprMVar clashTy
    let htrStx ← Lean.PrettyPrinter.delab ctx.htr
    let (rem, _) ← Lean.Elab.runTactic hclashMv.mvarId!
      (← `(tactic| rw [$(mkIdent hEq):ident,
        GRuleRegistry.step_theory $htrStx $(mkIdent hIdx):ident]; decide))
    unless rem.isEmpty do return false
    let falsePf ← mkAppM lemma_ #[.fvar (← findHyp g hIdx), .fvar (← findHyp g hMem), hclashMv]
    g.assign (← mkAppOptM ``False.elim #[some (← g.getType), some falsePf])
    pure true
  catch _ => pure false

/-- Apply an `actionOrigin A` reduction.  Locate the observation matching `A`,
invert it with `actionAtIdx_origin`, then case-split the emitting rule over the
registry: rules whose every action clashes `A` are discharged by
`not_emitter_of_clash`; each surviving rule becomes one branch, surfacing the
emitting step's data (`hi`/`hL`/`hpre`/`hprem`, the rule-equality `hRuleEq`, the
matched query `A` and the action equality `hAeqReplay`) into the goal context for
a subsequent `producer`. -/
private def applyActionOrigin (ctx : ReplayCtx) (g : MVarId) (a : Expr) :
    TacticM (Array (MVarId × ReplayCtx)) := g.withContext do
  -- find the matching observation
  let mut found? : Option (Expr × Expr) := none
  for hObs in ctx.obs do
    if found?.isNone then
      if let some matched ← matchObs ctx g a hObs then
        found? := some matched
  let some (hrunE, hAeq) := found?
    | throwError "replay: no antecedent observation matches the `actionOrigin` pattern"
  -- inject the surfaced facts and invert (`hAeqReplay` is used later by `producer`)
  let (_, g) ← g.note `hAeqReplay hAeq
  let (_, g) ← g.note `hReplayOrigin
    (← g.withContext (mkAppM ``actionAtIdx_origin #[ctx.htr, hrunE]))
  let oI := mkIdent `hReplayOrigin
  let hi := mkIdent `hReplayHi; let hL := mkIdent `hReplayHL
  let hrule := mkIdent `hReplayMem; let hpre := mkIdent `hReplayHpre
  let hprem := mkIdent `hReplayHprem; let s1 := mkIdent `hReplayS1
  let g ← run1 g (← `(tactic|
    obtain ⟨$hi:ident, $hL:ident, $hrule:ident, _hsideReplay, $s1:ident,
      $hpre:ident, $hprem:ident⟩ := $oI:ident))
  let htheory ← g.withContext do
    mkAppM ``GRuleRegistry.step_theory
      #[ctx.htr, .fvar (← findHyp g `hReplayHi)]
  let (htheoryId, g) ← g.note `hReplayTheory htheory
  let hsynStep ← g.withContext do
    mkAppM ``syntacticMatching_of_theory_eq #[.fvar htheoryId, ctx.hsyn]
  let (_, g) ← g.note `hReplaySyn hsynStep
  let htheorySymm ← g.withContext do mkAppM ``Eq.symm #[.fvar htheoryId]
  let hLStep ← rewriteWith g (.fvar (← findHyp g `hReplayHL))
    htheorySymm
  let (_, g) ← g.note `hReplayHLT hLStep
  -- expose the membership cons-structure and split per rule
  let (g, _, _) ← injectRulesEq g ctx.registry
  let hRulesEq := mkIdent `hRulesEq
  let g ← run1 g (← `(tactic|
    rw [$hRulesEq:ident] at $hrule:ident <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at $hrule:ident))
  let cases ← splitOrHyp g (← findHyp g `hReplayMem)
  -- classify each rule: discharge clashes via `not_emitter_of_clash`, keep survivors
  let mut survivors : Array (MVarId × ReplayCtx) := #[]
  for (gc, hEq) in cases do
    let gc ← gc.withContext (gc.rename hEq `hReplayRuleEq)
    let discharged ← dischargeClash ctx gc `hReplayHi `hReplayHLT `hReplayRuleEq a
      ``GProtocolRule.actions ``not_emitter_of_clash
    unless discharged do
      survivors := survivors.push (gc, ctx)
  return survivors

/-- The list of element `Expr`s of a (reduced) literal list field, e.g. the
premises / conclusions / actions of a rule literal. -/
private def litList (e : Expr) : MetaM (Array Expr) := do getListExprs (← whnf e)

/-- Delaborate `e` into a term `Syntax` (for splicing a concrete pattern literal
into a constructed tactic). -/
private def delabTerm (e : Expr) : MetaM (TSyntax `term) :=
  Lean.PrettyPrinter.delab e

/-- In a surviving `producer` branch (rule eq `hReplayProdEq`, producing step
`jReplay`/`hjReplay`, concluded fact `hCjReplay`), build the existential witness
`hReplayWitness : dt.actionAtIdx C jReplay`: the producing rule also *emitted* the
consequent action `C` (the goal is `∃ j, dt.actionAtIdx C j`), realising the
reachability consequent.  Surfaces `hReplayWitness` for the `contra` closer. -/
private def buildWitness (ctx : ReplayCtx) (g : MVarId) :
    TacticM (MVarId × ReplayCtx) := g.withContext do
  -- the consequent action `C` from the goal `∃ j, dt.actionAtIdx C j`
  let tgt ← whnfR (← g.getType)
  let body := tgt.getAppArgs[1]!          -- `fun j => dt.actionAtIdx C j`
  let (dtExpr, cAction, _) ← actionAtIdxParts (body.beta #[mkNatLit 0])
  -- the producing rule literal and the (single) action pattern that emits `C`
  let hProdEq ← findHyp g `hReplayProdEq
  let ruleLit := (← whnf (← hProdEq.getType)).getAppArgs[2]!
  let ruleActions ← mkAppM ``GProtocolRule.actions
    #[← mkAppM ``GLawfulProtocolRule.rule #[ruleLit]]
  let actPats ← litList ruleActions
  let some actPat := actPats[0]?
    | throwError "replay: the producing rule emits no action to witness the consequent"
  let actPatStx ← g.withContext (delabTerm actPat)
  let cActionStx ← g.withContext (delabTerm cAction)
  let dtT ← g.withContext (delabTerm dtExpr)
  let hCj := mkIdent `hReplayHCjT; let prodEq := mkIdent `hReplayProdEq
  let jIdx := mkIdent `hReplayHj; let jLt := mkIdent `hReplayHj'
  let frQ := mkIdent `hReplayFrQ
  let prodSyn := mkIdent `hReplayProdSyn
  let hfp := mkIdent `hReplayFp; let wit := mkIdent `hReplayWitness
  let hcev := mkIdent `hReplayCev
  let g ← run1 g (← `(tactic| rw [GStep.mem_conclusion] at $hCj:ident))
  let g ← run1 g (← `(tactic|
    obtain ⟨fpReplay, $hfp:ident, $hcev:ident⟩ := $hCj:ident))
  let g ← run1 g (← `(tactic| rw [$prodEq:ident] at $hfp:ident))
  let g ← run1 g (← `(tactic|
    simp only [List.mem_cons, List.not_mem_nil, or_false] at $hfp:ident))
  let g ← run1 g (← `(tactic| subst $hfp:ident))
  let g ← run1 g (← `(tactic|
    rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ $prodSyn:ident,
      GFactPattern.evalT_eq_eval_of_syntacticMatching _ $prodSyn:ident]
      at $hcev:ident))
  let g ← run1 g (← `(tactic| rw [$frQ:ident] at $hcev:ident))
  let g ← run1 g (← `(tactic|
    have $wit:ident :
        GDetailedTrace.actionAtIdx $dtT ($cActionStx) $jIdx:ident := by
      apply GDetailedTrace.actionAtIdx_intro $jLt:ident
      rw [GStep.mem_label, $prodEq:ident]
      refine ⟨$actPatStx, by simp, ?_⟩
      rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ $prodSyn:ident]
      simp_all [GActionPattern.eval, GFactPattern.eval, GTermPattern.eval, List.getD]))
  let witness ← g.withContext do pure (Expr.fvar (← findHyp g `hReplayWitness))
  return (g, { ctx with witness := some witness })

/-- Apply a `producer F` reduction inside a surviving `actionOrigin` branch.  The
emitting step's premise `F.eval qv` was available beforehand (`hReplayHprem`); trace
it to its origin (`fact_origin`) and case-split the producing rule over the registry,
discharging clashes via `not_producer_of_clash`.  Each surviving rule becomes one
branch surfacing `hReplayWitness : dt.actionAtIdx C j` — the producing step also
emitted the consequent action `C`, the existential witness the `contra` leaf
exhibits. -/
private def applyProducer (ctx : ReplayCtx) (g : MVarId) (f : Expr) :
    TacticM (Array (MVarId × ReplayCtx)) := g.withContext do
  -- the surviving emitter's rule literal (from `hReplayRuleEq`)
  let hRuleEq ← findHyp g `hReplayRuleEq
  let ruleLit := (← whnf (← hRuleEq.getType)).getAppArgs[2]!
  let rulePremises ← mkAppM ``GProtocolRule.premises
    #[← mkAppM ``GLawfulProtocolRule.rule #[ruleLit]]
  -- pick the emitter premise pattern that does NOT clash `F` (it evals to `F.eval qv`)
  let mut premPat? : Option Expr := none
  for p in ← litList rulePremises do
    if premPat?.isNone then
      let cl ← whnf (← mkAppM ``GFactPattern.clash #[p, f])
      if cl.isConstOf ``Bool.false then premPat? := some p
  let some premPat := premPat?
    | throwError "replay: no premise of the emitter matches the `producer` fact pattern"
  let premPatStx ← g.withContext (delabTerm premPat)
  let fStx ← g.withContext (delabTerm f)
  let qvStx ← g.withContext (delabTerm ctx.qv)
  let fEval ← mkAppM ``GFactPattern.eval #[f, ctx.qv]
  -- `hReplayFrQ : F.eval qv = <concrete fact>` (so memberships read concretely)
  let fConcrete ← withTransparency .all <| reduce fEval
  let (_, g) ← g.note `hReplayFrQ
    (← mkExpectedTypeHint (← mkEqRefl fEval) (← mkEq fEval fConcrete))
  -- the local names surfaced by `actionOrigin`
  let hL := mkIdent `hReplayHL; let hpre := mkIdent `hReplayHpre
  let hprem := mkIdent `hReplayHprem; let s1 := mkIdent `hReplayS1
  let ruleEq := mkIdent `hReplayRuleEq; let aeq := mkIdent `hAeqReplay
  let frQ := mkIdent `hReplayFrQ; let hRulesEq := mkIdent `hRulesEq
  let hap := mkIdent `hReplayAp; let hev := mkIdent `hReplayEv
  let hFr := mkIdent `hReplayFr
  let stepSyn := mkIdent `hReplaySyn
  -- invert the emitter's action to fix the valuation, build `F.eval qv ∈ s₁`, chase it
  let g ← run1 g (← `(tactic| rw [GStep.mem_label] at $hL:ident))
  let g ← run1 g (← `(tactic|
    obtain ⟨apReplay, $hap:ident, $hev:ident⟩ := $hL:ident))
  let g ← run1 g (← `(tactic| rw [$ruleEq:ident] at $hap:ident))
  let g ← run1 g (← `(tactic|
    simp only [List.mem_cons, List.not_mem_nil, or_false] at $hap:ident))
  let g ← run1 g (← `(tactic| subst $hap:ident))
  let hsynStx ← delabTerm ctx.hsyn
  let g ← run1 g (← `(tactic|
    rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ $stepSyn:ident,
      GActionPattern.evalT_eq_eval_of_syntacticMatching _ ($hsynStx)] at $hev:ident))
  let g ← run1 g (← `(tactic| rw [$aeq:ident] at $hev:ident))
  let g ← run1 g (← `(tactic|
    have $hFr:ident : GFactPattern.eval ($fStx) ($qvStx) ∈ $s1:ident := by
      apply $hprem:ident
      rw [GStep.mem_premise, $ruleEq:ident]
      refine ⟨$premPatStx, by simp, ?_⟩
      rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ $stepSyn:ident]
      rw [$frQ:ident]
      simp_all [GFactPattern.eval, GActionPattern.eval, GTermPattern.eval, List.getD]))
  let jIdx := mkIdent `hReplayHj; let jLt := mkIdent `hReplayHj'
  let cclMem := mkIdent `hReplayHCj; let memj := mkIdent `hReplayMemj
  let g ← run1 g (← `(tactic|
    obtain ⟨$jIdx:ident, $jLt:ident, _hjiReplay, $cclMem:ident, $memj:ident, -⟩ :=
      fact_origin $hpre:ident $hFr:ident))
  let htheory ← g.withContext do
    mkAppM ``GRuleRegistry.step_theory
      #[ctx.htr, .fvar (← findHyp g `hReplayHj')]
  let (htheoryId, g) ← g.note `hReplayProdTheory htheory
  let stepTheory := (← inferType htheory).getAppArgs[1]!
  let hsynStep ← g.withContext do
    mkAppM ``syntacticMatching_of_theory_eq #[.fvar htheoryId, ctx.hsyn]
  let (hsynId, g) ← g.note `hReplayProdSyn hsynStep
  let hEvalT ← g.withContext do
    mkAppM ``GFactPattern.evalT_eq_eval_of_syntacticMatching
      #[stepTheory, .fvar hsynId, f, ctx.qv]
  let hEvalTSymm ← g.withContext do mkAppM ``Eq.symm #[hEvalT]
  let hcjT ← rewriteWith g (.fvar (← findHyp g `hReplayHCj))
    hEvalTSymm
  let (_, g) ← g.note `hReplayHCjT hcjT
  -- expose the producing rule's membership and split
  let (g, _, _) ← injectRulesEq g ctx.registry
  let g ← run1 g (← `(tactic|
    rw [$hRulesEq:ident] at $memj:ident <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at $memj:ident))
  let cases ← splitOrHyp g (← findHyp g `hReplayMemj)
  let mut survivors : Array (MVarId × ReplayCtx) := #[]
  for (gc, hEq) in cases do
    let gc ← gc.withContext (gc.rename hEq `hReplayProdEq)
    let discharged ← dischargeClash ctx gc `hReplayHj' `hReplayHCjT `hReplayProdEq f
      ``GProtocolRule.conclusions ``not_producer_of_clash
    unless discharged do
      survivors := survivors.push (← buildWitness ctx gc)
  return survivors

-- ----------------------------------------------------------------------------
-- The recursive interpreter
-- ----------------------------------------------------------------------------

/-- Dispatch a single reduction, returning one `(subgoal, context)` branch per
case it produces (to be zipped against the plan node's sub-plans). -/
private def applyReduction (ctx : ReplayCtx) (g : MVarId) (r : Expr) :
    TacticM (Array (MVarId × ReplayCtx)) := do
  match (← whnf r).getAppFnArgs with
  | (``Refutation.Reduction.consumes, ra) =>
    let a ← reduce ra[ra.size - 3]!
    let l ← reduce ra[ra.size - 2]!
    let off := ra[ra.size - 1]!
    return #[← applyConsumes ctx g a l off]
  | (``Refutation.Reduction.freshUnique, _) =>
    return #[← applyFreshUnique ctx g]
  | (``Refutation.Reduction.producer, ra) =>
    let f ← reduce ra[ra.size - 1]!
    applyProducer ctx g f
  | (``Refutation.Reduction.actionOrigin, ra) =>
    let a ← reduce ra[ra.size - 1]!
    applyActionOrigin ctx g a
  | _ => throwError "replay: unsupported reduction{indentExpr r}"

/-- Discharge a `close` leaf by its closer.  `contra` closes BOTH the collision
shape (a surfaced `#i = #j` contradicting `#i ≠ #j`, via `omega`/`simp_all`) and
the reachability shape: if a `producer` branch surfaced a `witness`
(`dt.actionAtIdx C j`) for the existential consequent `∃ j, dt.actionAtIdx C j`,
exhibit it. -/
private def applyCloser (ctx : ReplayCtx) (g : MVarId) (c : Expr) : TacticM Unit := do
  match (← whnf c).getAppFnArgs with
  | (``Refutation.Closer.contra, _) =>
    -- reachability: exhibit the surfaced existential witness, if any
    if ctx.witness.isSome then
      if ← (try
              let (rem, _) ← Lean.Elab.runTactic g
                (← `(tactic| exact ⟨_, $(mkIdent `hReplayWitness):ident⟩))
              pure rem.isEmpty
            catch _ => pure false) then
        return
    let (remaining, _) ← Lean.Elab.runTactic g
      (← `(tactic| first | omega | assumption | simp_all))
    unless remaining.isEmpty do
      throwError "replay: the `contra` closer could not derive a contradiction \
        from the accumulated hypotheses"
  | _ => throwError "replay: unsupported closer{indentExpr c}"

/-- Try the `contra` closers on a branch without committing on failure: probe under
`withoutModifyingState`, and re-run for real only if the probe closed the goal.  Plans no
longer carry sub-plans for branches the closer discharges (the checker prunes them), so the
replay interpreter closes those branches itself. -/
private def tryCloseContra (ctx : ReplayCtx) (g : MVarId) : TacticM Bool := do
  let attempt : TacticM Bool := do
    if ctx.witness.isSome then
      if ← (try
              let (rem, _) ← Lean.Elab.runTactic g
                (← `(tactic| exact ⟨_, $(mkIdent `hReplayWitness):ident⟩))
              pure rem.isEmpty
            catch _ => pure false) then
        return true
    try
      let (remaining, _) ← Lean.Elab.runTactic g
        (← `(tactic| first | omega | assumption | simp_all))
      pure remaining.isEmpty
    catch _ => pure false
  let closed ← withoutModifyingState attempt
  if closed then
    discard <| attempt
  return closed

/-- Replay a `Plan` value against goal `g`, recursing structurally on the tree.  Branches
the `contra` closers discharge are closed inline (they carry no sub-plan); the remaining
open branches zip against the node's sub-plans. -/
private partial def replayPlan (ctx : ReplayCtx) (g : MVarId) (plan : Expr) :
    TacticM Unit := do
  match (← whnf plan).getAppFnArgs with
  | (``Refutation.Plan.close, args) =>
    applyCloser ctx g args[args.size - 1]!
  | (``Refutation.Plan.reduce, args) =>
    let r := args[args.size - 2]!
    let subPlans ← getListExprs args[args.size - 1]!
    let branches ← applyReduction ctx g r
    let mut openBranches : Array (MVarId × ReplayCtx) := #[]
    for gc in branches do
      unless ← tryCloseContra gc.2 gc.1 do
        openBranches := openBranches.push gc
    unless openBranches.size == subPlans.size do
      throwError "replay: reduction produced {openBranches.size} open case(s) but the plan \
        node carries {subPlans.size} sub-plan(s)"
    for (gc, p) in openBranches.zip subPlans do
      replayPlan gc.2 gc.1 p
  | _ => throwError "replay: expected a concrete `Plan` value{indentExpr plan}"

-- ----------------------------------------------------------------------------
-- The `replay` tactic: setup + interpret
-- ----------------------------------------------------------------------------

/-- `replay planTerm` proves a `tamarinProperty` goal by interpreting the
refutation `Plan` value `planTerm`. -/
elab "replay" planStx:term : tactic => do
  let planExpr ← Lean.Elab.Tactic.elabTerm planStx none
  -- Intro the universal vars, unfold `forallTraces`, intro `htr`/`hfu`/antecedent
  -- exactly as `tamarin_check` does.
  let g ← getMainGoal
  let (fvars1, g1) ← g.intros
  let g1u ← g1.deltaTarget (· == ``GRuleRegistry.forallTraces)
  let (fvars2, g2a) ← g1u.intros
  let (hAnd, g2) ← g2a.intro1
  let fvars := fvars1 ++ fvars2
  g2.withContext do
    let mut htr? : Option FVarId := none
    let mut hfu? : Option FVarId := none
    for f in fvars do
      match (← whnfR (← f.getType)).getAppFnArgs with
      | (``GRuleRegistry.DetailedTraces, _) => htr? := some f
      | (``GDetailedTrace.FreshUnique, _) => hfu? := some f
      | _ => pure ()
    let some htr := htr? | throwError "replay: no `DetailedTraces` hypothesis in scope"
    let some hfu := hfu? | throwError "replay: no `FreshUnique` hypothesis in scope"
    let htrArgs := (← htr.getType).getAppArgs
    let sig := htrArgs[0]!
    let registry := htrArgs[1]!
    let tsig ← mkAppM ``GProtocolSignature.toGTermSignature #[sig]
    let registryTheory ← mkAppM ``GRuleRegistry.theory #[registry]
    let synExpr ← mkAppM ``GTheory.syntacticMatching #[registryTheory]
    let hsynTy ← mkEq synExpr (mkConst ``Bool.true)
    -- `mkDecideProof` only *builds* `of_decide_eq_true (id (Eq.refl true))` — it performs
    -- no reduction, so a `false` flag used to slip past this guard and surface as a kernel
    -- type mismatch at the end of the declaration.  Reduce the flag ourselves.
    --
    -- Replay is legacy for a reason: every lemma it dispatches to (`rawObservation`'s
    -- `actionAtIdx_iff_of_syntacticMatching`, the `evalT_eq_eval_of_syntacticMatching`
    -- rewrites in the `actionOrigin`/`producer` arms, `collectTermBinds`' recovered
    -- `valuation m = t` equations) works at the *raw* valuation.  Under a carrier with
    -- collapse rules only the **normalized** valuation is pinned, so porting `replay` is
    -- not a gate flip: the whole interpreter has to move to normalized valuations, as
    -- `actionOrigin_sound` and `actionConsumes_premiseCS` did.  `check`/`certify` already
    -- run there.
    unless (← withDefault <| whnf synExpr).isConstOf ``Bool.true do
      throwError "replay: legacy replay requires a syntactic (identity-normalizing) theory; use `check`/`certify` for theory-aware plans"
    let hsyn ← mkDecideProof hsynTy
    let (hsynId, g2) ← g2.note `hReplayRegistrySyn hsyn
    -- The antecedent has one observation per `consumes`/`actionOrigin` in the plan.
    let obsPats ← collectObsPatterns planExpr
    let obs ← splitAnd g2 (Expr.fvar hAnd) obsPats.size
    -- Recover `qv` by matching each observation pattern against its conjunct.
    let mut binds : Array (Nat × Expr) := #[]
    for pat in obsPats, h in obs do
      let (_, observed, _) ← actionAtIdxParts (← inferType h)
      binds := binds ++ (← collectActionBinds pat observed)
    let qv ← buildReplayQv tsig binds
    let ctx : ReplayCtx :=
      { registry, hsyn := .fvar hsynId, tsig, qv, htr := .fvar htr, hfu := .fvar hfu,
        obs, consumed := #[] }
    replayPlan ctx g2 planExpr

end TamaleanCore.Refutation.Checker
