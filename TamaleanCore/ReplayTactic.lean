import TamaleanCore.Refutation
import TamaleanCore.ConsumeBridge
import TamaleanCore.Freshness
import TamaleanCore.DSL
import TamaleanCore.CheckerTactic

/-!
# `replay`: a Plan-value-driven refutation checker (Phase B)

`replay planTerm` proves a `tamarinProperty` collision goal of the **linear
collision** class by *interpreting* a refutation `Plan` value (the one a solver
would emit) and mechanically reproducing the hand proof in
`TamaleanMinimalExample.RefutationPlans.register_fresh_unique_refute`.

The plan it interprets is *linear*:

```
reduce (consumes A₁ L₁ off₁)
  [reduce (consumes A₂ L₂ off₂)
    [reduce (freshUnique nPat)
      [close contra]]]
```

`replay` reads the action/fact patterns and offsets **directly from the plan
term** (no reflection from the goal needed — the plan already contains them),
then for each `consumes` applies the verified `actionConsumesFactU_sound`
bridge, for the `freshUnique` applies `fresh_consumed_unique`, and for the
`contra` leaf discharges the `#i = #j` equality.

Only the linear collision class (`consumes` / `freshUnique` / `contra`) is
supported; `producer` / `actionOrigin` / branching raise `unsupported`.

The produced proof is kernel-checked: the plan term is untrusted scaffolding.
-/

namespace TamaleanCore

open Lean Lean.Meta Lean.Elab.Tactic Lean.Elab.Term

/-- The structured data we extract from a *linear* refutation `Plan` term:
a list of `consumes` reductions `(A, L, off)` followed by a single
`freshUnique nPat` reduction, capped by `close contra`. -/
private structure LinearPlan where
  consumes : Array (Expr × Expr × Expr)
  freshPat : Expr

/-- A linear plan node has exactly one case; extract it. -/
private def singleCase (cases : Expr) : MetaM Expr := do
  let cases ← whnf cases
  match cases.getAppFnArgs with
  | (``List.cons, #[_, hd, tl]) =>
    let tl ← whnf tl
    match tl.getAppFnArgs with
    | (``List.nil, _) => return hd
    | _ => throwError "replay: branching plans are unsupported (a node has \
        more than one case)"
  | _ => throwError "replay: a reduction node must have exactly one case"

/-- Reduce a `Plan` `Expr` to weak-head normal form and read off the linear
chain of `consumes` reductions followed by a `freshUnique`/`close contra`. -/
private partial def parseLinearPlan (e : Expr)
    (acc : Array (Expr × Expr × Expr) := #[]) : MetaM LinearPlan := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``Refutation.Plan.close, _) =>
    throwError "replay: a bare `close` is not a linear collision plan (needs a \
      `freshUnique` reduction first)"
  | (``Refutation.Plan.reduce, args) =>
    -- `reduce (r : Reduction Sig) (cases : List (Plan Sig))`
    let r ← whnf args[args.size - 2]!
    let cases := args[args.size - 1]!
    match r.getAppFnArgs with
    | (``Refutation.Reduction.consumes, rargs) =>
      let n := rargs.size
      -- Fully normalise the action/fact pattern defs (e.g. `regQ_ab`, `mv k`) to
      -- their underlying constructor form, so the downstream `simp` only needs the
      -- generic `eval` lemmas (no example-specific `def`s to name).
      let a ← reduce rargs[n - 3]! (skipTypes := false) (skipProofs := false)
      let l ← reduce rargs[n - 2]! (skipTypes := false) (skipProofs := false)
      let off := rargs[n - 1]!
      let sub ← singleCase cases
      parseLinearPlan sub (acc.push (a, l, off))
    | (``Refutation.Reduction.freshUnique, rargs) =>
      let nPat := rargs[rargs.size - 1]!
      let sub ← whnf (← singleCase cases)
      match sub.getAppFnArgs with
      | (``Refutation.Plan.close, cargs) =>
        let c ← whnf cargs[cargs.size - 1]!
        match c.getAppFnArgs with
        | (``Refutation.Closer.contra, _) =>
          if acc.isEmpty then
            throwError "replay: `freshUnique` needs at least one preceding \
              `consumes` reduction"
          return { consumes := acc, freshPat := nPat }
        | _ => throwError "replay: unsupported closer{indentExpr c}"
      | _ => throwError "replay: `freshUnique` must be followed by `close contra`\
          , got{indentExpr sub}"
    | (``Refutation.Reduction.producer, _) =>
      throwError "replay: unsupported reduction `producer` (only the linear \
        collision class is supported)"
    | (``Refutation.Reduction.actionOrigin, _) =>
      throwError "replay: unsupported reduction `actionOrigin` (only the linear \
        collision class is supported)"
    | _ => throwError "replay: unsupported reduction{indentExpr r}"
  | _ => throwError "replay: expected a concrete `Plan` value{indentExpr e}"

/-- Destructure a concrete `List` literal `Expr` into its element `Expr`s. -/
private partial def getListExprs (e : Expr) : MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.cons, #[_, a, tl]) => return #[a] ++ (← getListExprs tl)
  | (``List.nil, _) => return #[]
  | _ => throwError "replay: expected a concrete list{indentExpr e}"

/-- Match a (reduced) `GTermPattern` `Expr` against a concrete `GTerm` `Expr`,
collecting the bindings `metaId ↦ term` it induces.  A `metaVar ⟨k⟩` binds
`k ↦ term`; `func`/`concrete` carry no metas to bind here.  This recovers the
valuation the plan's meta numbering intends (which need *not* match the goal's
binder order). -/
private def collectTermBinds (pat term : Expr) : MetaM (Array (Nat × Expr)) := do
  match (← whnf pat).getAppFnArgs with
  | (``GTermPattern.metaVar, args) =>
    let idExpr ← whnf args[args.size - 1]!
    -- `idExpr` is `TermMetaId.mk k`; read off the literal `k`.
    let valExpr := idExpr.getAppArgs.back!
    match ← Lean.Meta.getNatValue? (← whnf valExpr) with
    | some k => return #[(k, term)]
    | none => throwError "replay: non-literal meta index{indentExpr idExpr}"
  | _ => return #[]

/-- Match a (reduced) `GActionPattern` `Expr` against a concrete `GAction`,
collecting the `metaId ↦ term` bindings from the argument lists. -/
private def collectActionBinds (pat observed : Expr) : MetaM (Array (Nat × Expr)) := do
  let pats ← getListExprs (← whnf pat).getAppArgs.back!
  let terms ← getListExprs (← whnfR observed).getAppArgs.back!
  let mut acc : Array (Nat × Expr) := #[]
  for p in pats, t in terms do
    acc := acc ++ (← collectTermBinds p t)
  return acc

/-- Build the valuation `qv := fun id => [t₀, t₁, …].getD id.val (.const "")`
from the binding map (`metaId ↦ term`), where the list places each term at its
meta index (gaps filled with the default `.const ""`). -/
private def buildReplayQv (tsig : Expr) (binds : Array (Nat × Expr)) : MetaM Expr := do
  let dflt ← mkAppOptM ``GTerm.const #[some tsig, some (mkStrLit "")]
  let size := binds.foldl (fun m (k, _) => max m (k + 1)) 0
  let mut elems : Array Expr := Array.replicate size dflt
  for (k, t) in binds do
    elems := elems.set! k t
  let valList ← mkListLit (← mkAppM ``GTerm #[tsig]) elems.toList
  withLocalDeclD `id (mkConst ``TermMetaId) fun idVar => do
    let idVal ← mkAppM ``TermMetaId.val #[idVar]
    mkLambdaFVars #[idVar] (← mkAppM ``List.getD #[valList, idVal, dflt])

/-- Split a (right-nested) conjunction `h` into its `n` leaf conjuncts. -/
private def splitAnd (g : MVarId) (h : Expr) : Nat → MetaM (Array Expr)
  | 0 => return #[]
  | 1 => return #[h]
  | n + 1 => g.withContext do
    let l ← mkAppM ``And.left #[h]
    let r ← mkAppM ``And.right #[h]
    return #[l] ++ (← splitAnd g r n)

/-- Rewrite the type of `h` along equation `heq : lhs = rhs`, returning a proof
of the rewritten type (used to massage hypothesis types). -/
private def rewriteWith (g : MVarId) (h heq : Expr) : MetaM Expr := g.withContext do
  let hty ← inferType h
  let r ← g.rewrite hty heq
  -- `r.eqProof : hty = r.eNew`; cast `h : hty` to `r.eNew`.
  mkAppM ``Eq.mp #[r.eqProof, h]

/-- Build the (open) rewrite equation `GFactPattern.eval_freshVal hfresh`,
leaving `qv`/`val` as metavariables — `rewrite` instantiates them by unifying
the equation's LHS against the hypothesis.  We assemble the application by hand
(rather than `mkAppM`/`mkAppOptM`) because those reject results with leftover
metavariables, which is exactly what an open rewrite term needs. -/
private partial def mkEvalFreshValEq (hfresh : Expr) : MetaM Expr := do
  let lemmaConst ← mkConstWithFreshMVarLevels ``GFactPattern.eval_freshVal
  go lemmaConst (← inferType lemmaConst)
where
  go (applied ty : Expr) : MetaM Expr := do
    match ← whnf ty with
    | .forallE _ dom body bi =>
      if bi.isExplicit then
        -- the explicit hypothesis slot: supply `hfresh`
        return mkApp applied hfresh
      else
        let mvar ← mkFreshExprMVar dom
        go (mkApp applied mvar) (body.instantiate1 mvar)
    | _ => return applied

/-- Replay one `consumes a l off` reduction on observation `hObs : A' @ idx`
(where `A'` is the concrete observed action).  Produces a proof of
`l.eval qv ∈ filterLinear dt[idx].premise`, with the `Fr` lowered to
`l.eval qv` by `eval_freshVal` (matching the hand proof). -/
private def buildConsume (g : MVarId) (registry qv htr a l off hObs : Expr) :
    MetaM Expr := g.withContext do
  -- Build `hAeq : a.eval qv = observed`, proved by `simp`, then rewrite `hObs`.
  let aEval ← mkAppM ``GActionPattern.eval #[a, qv]
  let observed := (← whnfR (← inferType hObs)).getAppArgs[2]!
  let aEqGoalTy ← mkEq aEval observed
  let aEqGoal ← mkFreshExprMVar aEqGoalTy
  let (aEqRemaining, _) ← Lean.Elab.runTactic aEqGoal.mvarId!
    (← `(tactic| simp [GActionPattern.eval, GTermPattern.eval, List.getD]))
  unless aEqRemaining.isEmpty do
    throwError "replay: could not establish `A.eval qv = observed action` for a \
      `consumes` reduction (remaining goal{indentD (← aEqRemaining[0]!.getType)})"
  let hAeq := aEqGoal
  -- Rewrite `hObs : actionAtIdx observed idx` to `actionAtIdx (a.eval qv) idx`.
  let rewritten ← rewriteWith g hObs (← mkAppM ``Eq.symm #[hAeq])
  -- Apply the consume bridge with three `by decide` side conditions.
  withOptions (·.setNat ``maxRecDepth 8000) do
    let hoff ← mkDecideProof (← mkAppM ``LE.le
      #[← mkAppM ``metaCeil #[← mkAppM ``GActionPattern.metas #[a]], off])
    let hlin ← mkDecideProof (← mkEq (← mkAppM ``GFactPattern.isLinear #[l])
      (mkConst ``Bool.true))
    let hchk ← mkDecideProof (← mkEq
      (← mkAppM ``actionConsumesFactCheckU #[registry, a, l, off]) (mkConst ``Bool.true))
    let consumed ← mkAppM ``actionConsumesFactU_sound
      #[registry, hoff, hlin, hchk, htr, qv, rewritten]
    -- Lower `l.eval (freshVal off qv …)` to `l.eval qv` via `eval_freshVal`.
    -- The lemma's `{qv}`/`{val}` implicits stay as metavariables here; `rewrite`
    -- instantiates them by unifying against the hypothesis type.
    let hfresh ← mkDecideProof (← mkAppM ``LE.le
      #[← mkAppM ``metaCeil #[← mkAppM ``GFactPattern.metas #[l]], off])
    let evalEq ← mkEvalFreshValEq hfresh
    rewriteWith g consumed evalEq

/-- Elaborate the `.1` projection of `e`.  For `e : ∃ h : i < n, …` (the shape
of `actionAtIdx`), this is the index bound `i < n`, matching the hand proof's
`hi.1`. -/
private def elabProj1 (e : Expr) : TermElabM Expr := do
  let stx ← Lean.PrettyPrinter.delab e
  Lean.Elab.Term.elabTermAndSynthesize (← `($stx |>.1)) none

/-- The `freshUnique` reduction + `contra` leaf: the two consumers of the shared
fresh fact coincide, giving `#i = #j` directly. -/
private def closeFreshUnique (g : MVarId) (registry htr hfu hObsI hObsJ hci hcj : Expr) :
    TermElabM Unit := g.withContext do
  withOptions (·.setNat ``maxRecDepth 8000) do
    let hwf ← mkAppM ``GRuleRegistry.frFromFresh_of_B
      #[← mkDecideProof (← mkEq (← mkAppM ``GRuleRegistry.frFromFreshB #[registry])
        (mkConst ``Bool.true))]
    -- `actionAtIdx … i = ∃ h : i < dt.length, …`; the hand proof's `hi.1`
    -- extracts the index bound.  Mirror it by elaborating the `.1` projection.
    let hiLt ← elabProj1 hObsI
    let hjLt ← elabProj1 hObsJ
    let proof ← mkAppM ``fresh_consumed_unique #[hwf, htr, hfu, hiLt, hjLt, hci, hcj]
    let goalTy ← g.getType
    unless ← isDefEq goalTy (← inferType proof) do
      throwError "replay: produced proof of{indentExpr (← inferType proof)}\n\
        does not match goal{indentExpr goalTy}"
    g.assign proof

/-- The `replay` tactic.  Takes a refutation `Plan` term for the linear
collision class and reproduces the verified hand proof. -/
elab "replay" planStx:term : tactic => do
  -- Parse the plan value first (its type also fixes the signature).
  let planExpr ← Lean.Elab.Tactic.elabTerm planStx none
  let lin ← parseLinearPlan planExpr
  -- Intro the universal vars, unfold `forallTraces`, intro `htr`/`hfu`/antecedent
  -- exactly as `tamarin_check` does.
  let g ← getMainGoal
  let (fvars1, g1) ← g.intros
  let g1u ← g1.deltaTarget (· == ``GRuleRegistry.forallTraces)
  let (fvars2, g2a) ← g1u.intros
  let (hAnd, g2) ← g2a.intro1
  let fvars := fvars1 ++ fvars2
  g2.withContext do
    -- find the trace-validity / fresh-uniqueness hypotheses
    let mut htr? : Option FVarId := none
    let mut hfu? : Option FVarId := none
    for f in fvars do
      let ty ← whnfR (← f.getType)
      match ty.getAppFnArgs with
      | (``GRuleRegistry.DetailedTraces, _) => htr? := some f
      | (``GDetailedTrace.FreshUnique, _) => hfu? := some f
      | _ => pure ()
    let some htr := htr?
      | throwError "replay: no `DetailedTraces` hypothesis in scope"
    let some hfu := hfu?
      | throwError "replay: no `FreshUnique` hypothesis in scope"
    let htrArgs := (← htr.getType).getAppArgs
    let sig := htrArgs[0]!
    let registry := htrArgs[1]!
    let tsig ← mkAppM ``GProtocolSignature.toGTermSignature #[sig]
    -- The antecedent is `A₁.eval ?? @ i  ∧  A₂.eval ?? @ j`.  Split it and obtain
    -- one observation hypothesis per `consumes` reduction.
    let andHyps ← splitAnd g2 (Expr.fvar hAnd) lin.consumes.size
    -- Recover the valuation `qv` from the plan's meta numbering: match each
    -- `consumes` action pattern against its observed action.  (The plan's meta
    -- indices need *not* coincide with the goal's binder order, so we cannot read
    -- `qv` off the binders — we read it off the matches, as the hand proof's
    -- `[a, b, n, c, d]` does.)
    let mut binds : Array (Nat × Expr) := #[]
    for k in [0:lin.consumes.size] do
      let (a, _, _) := lin.consumes[k]!
      let observed := (← whnfR (← inferType andHyps[k]!)).getAppArgs[2]!
      binds := binds ++ (← collectActionBinds a observed)
    let qv ← buildReplayQv tsig binds
    -- For each `consumes (A,L,off)` produce a linear-membership hypothesis
    -- `Fr (nPat.eval qv) ∈ filterLinear dt[idx].premise`, plus the index bound.
    let mut consumeHyps : Array Expr := #[]
    for k in [0:lin.consumes.size] do
      let (a, l, off) := lin.consumes[k]!
      let hObs := andHyps[k]!
      consumeHyps := consumeHyps.push
        (← buildConsume g2 registry qv (Expr.fvar htr) a l off hObs)
    -- `freshUnique`: the two observed steps consume the same `Fr n`, so coincide.
    -- We support exactly two `consumes` (the collision pair).
    unless lin.consumes.size == 2 do
      throwError "replay: the linear collision class expects exactly two \
        `consumes` reductions (got {lin.consumes.size})"
    let hci := consumeHyps[0]!
    let hcj := consumeHyps[1]!
    let hObsI := andHyps[0]!
    let hObsJ := andHyps[1]!
    closeFreshUnique g2 registry (Expr.fvar htr) (Expr.fvar hfu) hObsI hObsJ hci hcj

end TamaleanCore
