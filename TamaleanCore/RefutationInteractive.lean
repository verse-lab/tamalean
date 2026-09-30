import TamaleanCore.RefutationTactic
import TamaleanCore.RefutationSearch
import TamaleanCore.LemmaReuse

/-!
# Interactive refutation tactics — the plan as a tactic language

Where `check`/`check_open` execute a whole `Plan` value in one kernel step, these
tactics expose the interpreter's **per-step transition** as individual Lean tactics,
so a refutation is built one reduction at a time with the constraint store visible
in the info view.

## Basic tactics (one reduction ↦ one tactic)

* `refute_enter [using refs]` — reflect a `tamarinProperty` goal into its seed
  constraint context and hand it back as `⊢ CtxRealized registry dt ctx → False`
  (built on `check_open`'s reflection front-end via `checkOpenCore … (deReflect := false)`).
* `rstep r [using refs]` — apply one `Reduction`, leaving one subgoal per **surviving**
  successor case (branches the contra closer discharges are inferred, matching the plan
  checker's pruned semantics); backed by the verified `checkReductionPruned_step`.
* `rclose [using refs]` — discharge the current leaf with the `contra` closer, via
  `checkPlan_sound` at `.close .contra`.
* `realize` / `realize!` — de-reflect the current leaf into ordinary Lean hypotheses
  (`tv`, `iv`, `henv`); `realize!` then runs the fixed `omega/grind/simp_all` cocktail.

## Combinators (the greedy strategy, run from the live goal)

The interactive analogue of the plan synthesizer `RefutationSearch.goGreedy`.  They
read the reflected `ctx` back out of the goal and call the **existing** search
functions to pick moves, then drive the basic tactics above.

* `chase [using refs]` — one greedy node action: close if possible (directly or via
  the saturation suffix), else apply the first accepted chase move; a stuck node
  reports `stuckReason`'s actionable `missingSource F`.
* `close_suffix [using refs]` — run the saturation suffix (`tryCloseSuffix`)
  and close if it reaches a contradiction.
* `refute [using refs]` — loop `chase` to completion; leaves genuinely stuck leaves
  as open reflected goals for `realize`/`rstep` to finish.
* `certify_leaf [fuel] [using refs] [with lemmas]` — seed the lemmas into the current leaf,
  synthesize the rest of it with compiled, untrusted search, emit the resulting plan as a
  literal term, and have the kernel check it with `checkPlan`.

All soundness rests on the same lemmas as `check`: `checkReduction_step` /
`checkPlan_sound`.  The search (`RefutationSearch`) stays untrusted — it only *chooses*
moves; every applied step is re-checked by the kernel.
-/

namespace TamaleanCore.Refutation.Interactive

open TamaleanCore TamaleanCore.Refutation TamaleanCore.Refutation.Checker
open Lean Lean.Meta Lean.Elab.Tactic

/-! ## Shared plumbing -/

/-- Recover the `DetailedTraces` and `FreshUnique` hypotheses from the local
context.  Every interactive refutation goal keeps them as fvars (introduced by
`refute_enter`), exactly as the whole-plan `check`/`check_open` front-end does. -/
def recoverTraceHyps : TacticM (FVarId × FVarId) := do
  let mut htr? : Option FVarId := none
  let mut hfu? : Option FVarId := none
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    match (← whnfR ldecl.type).getAppFnArgs with
    | (``GRuleRegistry.DetailedTraces, _) => htr? := some ldecl.fvarId
    | (``GDetailedTrace.FreshUnique, _)   => hfu? := some ldecl.fvarId
    | _ => pure ()
  let some htr := htr? |
    throwError "no `DetailedTraces` hypothesis in scope — is this a refutation goal produced by `refute_enter`?"
  let some hfu := hfu? | throwError "no `FreshUnique` hypothesis in scope"
  return (htr, hfu)

/-- Read `(sig, registry, dt, ctx)` out of an interactive goal of the shape
`⊢ CtxRealized registry dt ctx → False`. -/
def parseInteractiveGoal (g : MVarId) : MetaM (Expr × Expr × Expr × Expr) := do
  let tgt ← whnfR (← g.getType)
  let .forallE _ dom body _ := tgt
    | throwError "expected a goal `CtxRealized … → False`, got{indentExpr tgt}"
  unless body.isConstOf ``False do
    throwError "expected the goal's codomain to be `False`, got{indentExpr tgt}"
  match_expr (← whnfR dom) with
  | CtxRealized sig registry dt ctx => return (sig, registry, dt, ctx)
  | _ => throwError "expected the goal's hypothesis to be `CtxRealized …`, got{indentExpr dom}"

/-- Elaborate the optional `using refs` clause at the source-refinement list type
for `registry`.  Without a `using` clause the registry's registered
`DefaultSources` instance supplies the refinements (`[]` via the blanket
instance if the protocol registered none); an explicit `using refs` replaces
the default.  Resolution is **per invocation**: a `using` on `refute_enter` is
not remembered by later bare steps — deviating proofs repeat `using` per step. -/
def elabRefs (registry : Expr) (refsStx? : Option Syntax) : TacticM Expr := do
  let refTy ← mkAppM ``SourceRefinement #[registry]
  match refsStx? with
  | some refsStx => Lean.Elab.Tactic.elabTerm refsStx (some (← mkAppM ``List #[refTy]))
  | none => mkAppOptM ``DefaultSources.sources #[none, some registry, none]

/-- Elaborate the `with lemmas` clause at the reusable-lemma list type for `registry`, or
take the registry's `DefaultLemmas` (none unless the model registered some). -/
def elabLemmas (registry : Expr) (lemmasStx? : Option Syntax) : TacticM Expr := do
  match lemmasStx? with
  | some stx =>
      Lean.Elab.Tactic.elabTerm stx (some (← mkAppM ``List #[← mkAppM ``ReusableLemma #[registry]]))
  | none => mkAppOptM ``DefaultLemmas.lemmas #[none, some registry, none]

private unsafe def evalBoolImpl (e : Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolImpl]
private def evalBool (_e : Expr) : MetaM Bool := return false

/-- Seed every lemma of `lemmasExpr` into the current refutation goal: each is added as a
formula constraint, its variables moved above the context's (`ReusableLemma.seed`).  A lemma the
context already holds (`ReusableLemma.seededIn`) is skipped. -/
def seedLemmasCore (lemmasExpr : Expr) : TacticM Unit := do
  let lemmas ← peelList lemmasExpr
  for L in lemmas do
    let g ← getMainGoal
    g.withContext do
      let (_sig, registry, dt, ctx) ← parseInteractiveGoal g
      -- compiled; a lemma that cannot be evaluated is seeded
      if (← try evalBool (← mkAppM ``ReusableLemma.seededIn #[L, ctx]) catch _ => pure false)
      then return
      let (htr, hfu) ← recoverTraceHyps
      let natOf (e : Expr) : MetaM Nat := do
        match ← Lean.Meta.getNatValue? (← kernelWhnf e) with
        | some n => return n
        | none => throwError "reuse: could not evaluate a context ceiling{indentExpr e}"
      let offM ← natOf (← mkAppM ``ctxTermCeil #[ctx])
      let offT ← natOf (← mkAppM ``ctxSlotCeil #[ctx])
      let seeded ← mkAppM ``ReusableLemma.seeded #[L, mkNatLit offM, mkNatLit offT]
      let newCtx ← mkAppM ``List.cons #[← mkAppM ``Constraint.formula #[seeded], ctx]
      let m ← mkFreshExprSyntheticOpaqueMVar
        (← mkArrow (← mkAppM ``CtxRealized #[registry, dt, newCtx]) (mkConst ``False))
      g.assign (← mkAppM ``ReusableLemma.seed
        #[L, mkNatLit offM, mkNatLit offT, .fvar htr, .fvar hfu, m])
      replaceMainGoal [m.mvarId!]

/-- `reuse lemmas` — seed proved lemmas (a list of `ReusableLemma`s) into the current
refutation goal, for `instantiate` steps and the search to use. -/
elab "reuse " lemmasStx:term : tactic => do
  let g ← getMainGoal
  let lemmasExpr ← g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    elabLemmas registry (some lemmasStx)
  seedLemmasCore lemmasExpr

/-- Seed the lemmas of a `with` clause, or the registry's `DefaultLemmas` without one, into the
current refutation goal, skipping those it already holds: the entry of `certify`, `check?` and
`check!`, and of `certify_leaf` and `refute!` on a leaf. -/
def seedWithClause (lemmasStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let lemmasExpr ← g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    elabLemmas registry lemmasStx?
  seedLemmasCore lemmasExpr

/-- An empty per-path search memo for `sig`. -/
def emptyMemo (sig : Expr) : MetaM Expr :=
  return mkApp (mkConst ``Search.Memo.empty) sig

/-- Discharge `m` by `native_decide`, **checking that it actually closed**.
`runTactic` collects a failing `native_decide` into the state it returns rather
than throwing, so dropping that state would leave `m` unassigned and the whole
declaration carrying a metavariable — a kernel error far from its cause.  Here
a rejected plan is reported where it happens. -/
def nativeDischarge (tac : String) (m : MVarId) : TacticM Unit := do
  discard <| Lean.Elab.runTactic m (← `(tactic| native_decide))
  if (← getExprMVarAssignment? m).isNone then
    throwError "{tac}: the synthesized plan was rejected by the verified checker \
      (`native_decide` did not close `checkPlan … = true`).  This is a search bug, \
      not a property failure: continue by hand from this leaf with \
      `steps?`/`chase`/`origin`, or report the context."

/-- Fold `List.forall_mem_cons` from the right to package per-successor proofs
`pfs[i] : CtxRealized registry dt litCtxs[i] → False` into the membership form
`∀ ctx' ∈ litCtxs, CtxRealized registry dt ctx' → False` that
`checkReduction_step`'s `hcases` argument expects (mirrors `checkOpenCore`). -/
def mkMemForall (registry dt sig : Expr) (litCtxs pfs : Array Expr) : MetaM Expr := do
  let ctxTy ← mkAppM ``Ctx #[sig]
  let P ← withLocalDeclD `l ctxTy fun l => do
    mkLambdaFVars #[l]
      (← mkArrow (← mkAppM ``CtxRealized #[registry, dt, l]) (mkConst ``False))
  let mut acc ← mkAppOptM ``List.forall_mem_nil #[some ctxTy, some P]
  let mut tailList ← mkListLit ctxTy []
  for i in [0:litCtxs.size] do
    let idx := litCtxs.size - 1 - i
    let hd := litCtxs[idx]!
    let pair ← mkAppM ``And.intro #[pfs[idx]!, acc]
    let iff ← mkAppOptM ``List.forall_mem_cons #[some ctxTy, some P, some hd, some tailList]
    acc ← mkAppM ``Iff.mpr #[iff, pair]
    tailList ← mkAppM ``List.cons #[hd, tailList]
  return acc

/-- Discharge an interactive leaf `g : CtxRealized registry dt ctx → False` by a
whole `Plan` (verified in the kernel by `checkPlan_sound` + `decide`).  This is
`check`'s back-half applied at an arbitrary leaf; `rclose` and the suffix
combinators funnel through it. -/
def dischargeWithPlan (g : MVarId) (registry ctx : Expr) (htr hfu : FVarId)
    (refsExpr planExpr : Expr) : TacticM Unit := do
  let hchk ← unlimited <| mkDecideProof
    (← mkEq (← mkAppM ``checkPlan #[registry, refsExpr, ctx, planExpr]) (mkConst ``Bool.true))
  g.assign (← mkAppM ``checkPlan_sound
    #[registry, refsExpr, .fvar htr, .fvar hfu, planExpr, ctx, hchk])

/-- Apply one reduction `rExpr` to leaf `g : CtxRealized registry dt ctx → False`,
returning the per-successor obligation mvars.  Assumes it runs inside `g.withContext`.
Fails if the reduction does not apply.  This is the verified core of `rstep`. -/
def applyReductionCore (g : MVarId) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (refsExpr rExpr : Expr) : TacticM (List MVarId) := do
  let scrut ← mkAppM ``checkReductionPruned #[registry, refsExpr, ctx, rExpr]
  let scrutV ← kernelWhnf scrut
  let ctxsExpr ← match_expr scrutV with
    | Option.some _ l => pure l
    | Option.none _ =>
        throwError "this reduction does not apply to the current context{indentExpr rExpr}"
    | _ => throwError "reduction evaluation got stuck at{indentExpr scrutV}"
  let litCtxs ← ((← peelList ctxsExpr).mapM (literalCtx sig) : MetaM (Array Expr))
  let litList ← mkListLit (← mkAppM ``Ctx #[sig]) litCtxs.toList
  let hred ← unlimited <| mkDecideProof (← mkEq scrut (← mkAppM ``Option.some #[litList]))
  let mut mvars : Array MVarId := #[]
  let mut pfs : Array Expr := #[]
  for lit in litCtxs do
    let m ← mkFreshExprMVar
      (← mkArrow (← mkAppM ``CtxRealized #[registry, dt, lit]) (mkConst ``False))
    mvars := mvars.push m.mvarId!
    pfs := pfs.push m
  let hcases ← mkMemForall registry dt sig litCtxs pfs
  g.assign (← mkAppM ``checkReductionPruned_step
    #[registry, refsExpr, .fvar htr, .fvar hfu, ctx, rExpr, litList, hred, hcases])
  return mvars.toList

/-! ## Basic per-step tactics -/

/-- Apply one reduction step, leaving one subgoal per successor case. -/
def rstepCore (rStx : Syntax) (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let mut rExpr ← Lean.Elab.Tactic.elabTerm rStx (some (← mkAppM ``Reduction #[sig]))
    rExpr ← instantiateMVars rExpr
    if rExpr.hasExprMVar then
      throwError "rstep: the reduction must be fully determined (no holes){indentExpr rExpr}"
    replaceMainGoal (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr)

/-- Close the current interactive leaf with the syntactic `contra` closer. -/
def rcloseCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, _dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let closer := mkConst ``Closer.contra
    unless (← kernelWhnf (← mkAppM ``checkCloserT #[registry, ctx, closer])).isConstOf
        ``Bool.true do
      throwError "rclose: the `contra` closer does not fire — no syntactic contradiction \
        in the current context{indentExpr ctx}"
    g.withContext do
      dischargeWithPlan g registry ctx htr hfu refsExpr
        (← mkAppOptM ``Plan.close #[some sig, some closer])
    replaceMainGoal []

/-- Enter interactive refutation mode: reflect the goal into its seed context. -/
def refuteEnterCore (refsStx? : Option Syntax) : TacticM Unit := do
  let refsStx : Syntax ← match refsStx? with
    | some s => pure s
    | none   => pure (← `(TamaleanCore.DefaultSources.sources)).raw
  checkOpenCore (partialLeaves := false) (deReflect := false) refsStx none

/-! ## Greedy combinators -/

/-- Evaluate the head of `acceptedMoves registry refs ctx memo` through the kernel,
returning the chosen `Reduction` `Expr` (or `none` if there are no accepted moves). -/
def acceptedHead (registry refsExpr ctx memoExpr : Expr) : TacticM (Option Expr) := do
  let movesV ← kernelWhnf (← mkAppM ``Search.acceptedMoves #[registry, refsExpr, ctx, memoExpr])
  match_expr movesV with
  | List.cons _ hd _ =>
      -- reduce the head pair through the KERNEL (not `Meta.whnf`, which is
      -- heartbeat-limited and re-runs `checkReduction` on large contexts)
      match_expr (← kernelWhnf hd) with
      | Prod.mk _ _ r _ => return some r
      | _ => throwError "chase: malformed accepted-move entry{indentExpr hd}"
  | _ => return none

/-- Render `stuckReason`'s outcome as a user-facing error message. -/
def stuckMessage (registry refsExpr ctx : Expr) : TacticM MessageData := do
  let reasonV ← kernelWhnf (← mkAppM ``Search.stuckReason #[registry, refsExpr, ctx])
  match_expr reasonV with
  | Search.SearchError.missingSource _ F =>
      return m!"no accepted move and no source abstracts the attacker fact{indentExpr F}\n\
        add a `SourceRefinement` for it and pass it via `using`."
  | _ => return m!"no accepted move (search exhausted at this node)."

/-- One greedy node action (mirrors a single `goGreedy` step): try the direct
closer, then the saturation suffix, else the first accepted chase move.  Returns
the successor obligation mvars (empty if the node closed).  Assumes `g.withContext`. -/
def chaseNode (g : MVarId) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (refsExpr memoExpr : Expr) : TacticM (List MVarId) := do
  -- 1. direct closer
  if (← kernelWhnf (← mkAppM ``checkCloserT #[registry, ctx, mkConst ``Closer.contra])).isConstOf
      ``Bool.true then
    dischargeWithPlan g registry ctx htr hfu refsExpr
      (← mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)])
    return []
  -- 2. the full saturation suffix (kernel-reducible, `chainUnique` included)
  let suffixV ← kernelWhnf (← mkAppM ``Search.tryCloseSuffix #[registry, refsExpr, ctx])
  match_expr suffixV with
  | Option.some _ suffixPlan =>
      dischargeWithPlan g registry ctx htr hfu refsExpr suffixPlan
      return []
  | _ =>
    -- 3. first accepted chase move
    match ← acceptedHead registry refsExpr ctx memoExpr with
    | some rExpr => applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr
    | none => throwError ("chase: " ++ (← stuckMessage registry refsExpr ctx))

/-- One greedy step from the live goal, leaving successor branches as goals. -/
def chaseCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    replaceMainGoal (← chaseNode g sig registry dt ctx htr hfu refsExpr (← emptyMemo sig))

/-- Run the saturation suffix and close the leaf if it reaches a contradiction. -/
def closeSuffixCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let suffixV ← kernelWhnf (← mkAppM ``Search.tryCloseSuffix #[registry, refsExpr, ctx])
    match_expr suffixV with
    | Option.some _ suffixPlan =>
        dischargeWithPlan g registry ctx htr hfu refsExpr suffixPlan
        replaceMainGoal []
    | _ => throwError "close_suffix: the saturation suffix did not reach a contradiction here."

/-- Recursively drive the greedy loop under `g`, threading the per-path memo and a
fuel bound; returns the genuinely stuck leaves as open reflected goals. -/
partial def refuteGoal (fuel : Nat) (refsExpr memoExpr : Expr) (g : MVarId) :
    TacticM (List MVarId) :=
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    -- close directly or via the suffix
    if (← kernelWhnf (← mkAppM ``checkCloserT #[registry, ctx, mkConst ``Closer.contra])).isConstOf
        ``Bool.true then
      dischargeWithPlan g registry ctx htr hfu refsExpr
        (← mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)])
      return []
    let suffixV ← kernelWhnf (← mkAppM ``Search.tryCloseSuffix #[registry, refsExpr, ctx])
    match_expr suffixV with
    | Option.some _ suffixPlan =>
        dischargeWithPlan g registry ctx htr hfu refsExpr suffixPlan
        return []
    | _ =>
      if fuel == 0 then return [g]
      match ← acceptedHead registry refsExpr ctx memoExpr with
      | none => return [g]
      | some rExpr =>
          let subs ← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr
          let memo' ← kernelWhnf
            (← mkAppM ``Search.Memo.update #[registry, refsExpr, ctx, memoExpr, rExpr])
          let mut leftover : List MVarId := []
          for s in subs do
            leftover := leftover ++ (← refuteGoal (fuel - 1) refsExpr memo' s)
          return leftover

/-- Loop `chase` to completion, leaving stuck leaves as open goals. -/
def refuteCore (refsStx? : Option Syntax) (maxFuel : Nat := 26) : TacticM Unit := do
  let g ← getMainGoal
  let (sig, registry) ← g.withContext do
    let (sig, registry, _, _) ← parseInteractiveGoal g
    return (sig, registry)
  let refsExpr ← g.withContext (elabRefs registry refsStx?)
  let memo ← g.withContext (emptyMemo sig)
  let leftover ← refuteGoal maxFuel refsExpr memo g
  replaceMainGoal leftover
  unless leftover.isEmpty do
    logInfo m!"refute: {leftover.length} leaf goal(s) remain open — finish with `realize`/`rstep`, \
      or add sources so the chase can close them."

/-! ## Named-fact surface

The reflected goal's context is a literal, so tactics can speak the protocol's own
vocabulary: `chase Psk` finds the `Psk`-fact in the context and applies its `producer`
reduction; `origin Running` does the same for an observed action; `collide 7` is
`freshUnique` on `?7`.  A fact or action is named by **the registry's own name for
it** — `Sig.factName`/`Sig.actionName` (`St_R_1`, `Psk`, `Secret`), the builtin's
name for `In`/`Out`/`Fr`/`KU`/`KD`/`K`, and `FreshBuiltin` for the built-in `Fresh` action
(`Fresh` is a protocol action's name) — which is exactly the spelling
every rendering prints (the goal, `visualize`, `steps?`, the graph panel).  There
is no second spelling: the Lean constructor identifier (`Fact.St_R_1`) names the
symbol when you *write* rules, not when you drive a proof.  Ambiguity is an error
listing the candidates; disambiguate with a 1-based occurrence index
(`chase Psk 2`). -/

private unsafe def evalStringCompiledImpl (e : Expr) : MetaM (Option String) := do
  try return some (← evalExpr String (mkConst ``String) e)
  catch _ => return none

@[implemented_by evalStringCompiledImpl]
private def evalStringCompiled (_e : Expr) : MetaM (Option String) := return none

/-- The `String` a closed expression denotes.  Kernel reduction settles the usual
case (a `factName` defined by cases returns a literal outright); a *computed*
name — `"St_" ++ role s` — does not reduce to a literal, so fall back to the
compiled evaluator, which is exactly what produces the rendered name in
`visualize`/`steps?`/the panel.  Both sides therefore always agree. -/
private def evalString? (e : Expr) : MetaM (Option String) := do
  match ← kernelWhnf e with
  | .lit (.strVal s) => return some s
  | _ => evalStringCompiled e

/-- The constructor-identifier suffix of a symbol (`Fact.St_R_1` ↦ `St_R_1`), used
only as a last resort for a signature whose `factName` does not reduce. -/
private def ctorSuffix? (sym : Expr) : MetaM (Option Name) := do
  match (← whnf sym).getAppFn with
  | .const (.str _ suffix) _ => return some (Name.mkSimple suffix)
  | _ => return none

/-- The name of a fact pattern's head: the registry's display name. -/
private def factHeadName (F : Expr) : MetaM (Option Name) := do
  match_expr (← whnfR F) with
  | GFactPattern.In _ _ => return some `In
  | GFactPattern.Out _ _ => return some `Out
  | GFactPattern.Fr _ _ => return some `Fr
  | GFactPattern.KU _ _ => return some `KU
  | GFactPattern.KD _ _ => return some `KD
  | GFactPattern.ProtoFact sig sym _ => do
      match ← evalString? (← mkAppM ``GProtocolSignature.factName #[sig, sym]) with
      | some s => return some (Name.mkSimple s)
      | none => ctorSuffix? sym
  | _ => return none

/-- The name of an action pattern's head: the registry's display name. -/
private def actionHeadName (A : Expr) : MetaM (Option Name) := do
  match_expr (← whnfR A) with
  | GActionPattern.Fresh _ _ => return some `FreshBuiltin
  | GActionPattern.K _ _ => return some `K
  | GActionPattern.KU _ _ => return some `KU
  | GActionPattern.ProtoAction sig sym _ => do
      match ← evalString? (← mkAppM ``GActionSignature.actionName #[sig, sym]) with
      | some s => return some (Name.mkSimple s)
      | none => ctorSuffix? sym
  | _ => return none

/-- Every `factInState` entry of the literal context, with its head name. -/
private def ctxFacts (ctx : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let mut out := #[]
  for c in ← peelList ctx do
    match_expr (← whnf c) with
    | Constraint.factInState _ F slot =>
        if let some n ← factHeadName F then out := out.push (n, F, slot)
    | _ => pure ()
  return out

/-- Every observed action of the literal context, with its head name. -/
private def ctxObserved (ctx : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let mut out := #[]
  for c in ← peelList ctx do
    match_expr (← whnf c) with
    | Constraint.formula _ phi =>
        match_expr (← whnf phi) with
        | NNFFormula.atom _ pol atom =>
            if (← whnf pol).isConstOf ``Bool.true then
              match_expr (← whnf atom) with
              | FormulaAtom.action _ A slot =>
                  if let some n ← actionHeadName A then out := out.push (n, A, slot)
              | _ => pure ()
        | _ => pure ()
    | _ => pure ()
  return out

/-- Select the entries named exactly `target`, by the optional 1-based index.
A miss lists the names the context *does* offer (there is exactly one spelling
per symbol — the registry's), ambiguity lists the candidates. -/
private def pickMatch (what : String) (target : Name) (idx? : Option Nat)
    (entries : Array (Name × Expr × Expr)) : TacticM (Expr × Expr) := do
  let ms := (entries.filter (fun m => m.1 == target)).map (·.2)
  if ms.isEmpty then
    let avail := (entries.map (·.1)).toList.eraseDups
    if avail.isEmpty then
      throwError "{what} {target}: the context offers nothing to {what}"
    throwError m!"{what} {target}: nothing named `{target}` in the context — \
available: {MessageData.joinSep (avail.map (m!"`{·}`")) ", "}"
  match idx? with
  | none =>
      if h : ms.size = 1 then return ms[0]
      else
        let listing ← ms.toList.mapM fun (F, s) => do
          return m!"\n  {F} @ {s}"
        throwError m!"{what} {target}: {ms.size} candidates — pick one with \
`{what} {target} <n>` (1-based):{MessageData.joinSep listing ""}"
  | some n =>
      if n == 0 then
        throwError "{what} {target}: indices are 1-based (1–{ms.size})"
      if h : n - 1 < ms.size then return ms[n - 1]
      else throwError "{what} {target}: index {n} out of range (1–{ms.size})"

/-- Targeted `chase`: `producer` on the context fact named `f`. -/
def chaseNamedCore (fStx : Ident) (idx? : Option Nat) (refsStx? : Option Syntax) :
    TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let (F, _) ← pickMatch "chase" fStx.getId idx? (← ctxFacts ctx)
    let rExpr ← mkAppM ``Reduction.producer #[F]
    replaceMainGoal (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr)

/-- Targeted `origin`: `actionOrigin` on the observed action named `a`. -/
def originNamedCore (aStx : Ident) (idx? : Option Nat) (refsStx? : Option Syntax) :
    TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let (A, _) ← pickMatch "origin" aStx.getId idx? (← ctxObserved ctx)
    let rExpr ← mkAppM ``Reduction.actionOrigin #[A]
    replaceMainGoal (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr)

/-- `collide n`: `freshUnique` on the metavariable `?n`. -/
def collideCore (n : Nat) (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let idE ← mkAppM ``TermMetaId.mk #[mkNatLit n]
    let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
    let tsig ← mkAppM ``GActionSignature.toGTermSignature #[actionSig]
    let tE ← mkAppOptM ``GTermPattern.metaVar #[some tsig, some idE]
    let rExpr ← mkAppM ``Reduction.freshUnique #[tE]
    replaceMainGoal (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr)

/-! ## `check?` — synthesize, then check

The fully automatic mode: reflect the goal, run the kernel-reducible greedy search
on the seed, and hand the emitted plan to the verified checker.  A compiled run of
the *same* search reports failures fast and precisely (`missingSource`), so a
failing `check?` tells you exactly where to start guiding by hand.

`check?`, `check!` and `refute!` seed lemmas as `certify` does: those of a `with lemmas` clause,
or else the registry's `DefaultLemmas` (none unless the model registers some).  The search then
instantiates them before any other move, and runs the passes `certify` runs (`searchPasses`).
`check?`'s compiled precheck finds the pass that succeeds (`synthPass`), and the kernel runs
that pass alone.  The kernel still pays for the whole search of that pass: on
`secrecy_KU_ordered_honest` (MinimalPSK), which needs the second pass, it did not finish in five
minutes of CPU time.  Such goals are `certify`'s, whose search runs compiled. -/

private unsafe def evalSynthPassImpl (e : Expr) : MetaM (Except String Nat) :=
  evalExpr (Except String Nat)
    (mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String) (mkConst ``Nat)) e

@[implemented_by evalSynthPassImpl]
private def evalSynthPass (_e : Expr) : MetaM (Except String Nat) := return .error ""

private unsafe def evalSynthOutcomeImpl (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

@[implemented_by evalSynthOutcomeImpl]
private def evalSynthOutcome (_e : Expr) : MetaM String := return ""

/-- `check!`: like `check?`, but the synthesized plan appears as a closed term
(`synthPlan …`) and its acceptance is discharged by `native_decide` — no kernel
search, so it scales to goals whose in-kernel synthesis would exhaust memory.
Trust: adds the compiler axiom (`Lean.ofReduceBool`), exactly like any
`native_decide` proof. -/
def checkSynthNativeCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  refuteEnterCore refsStx?
  if (← getGoals).isEmpty then return   -- the reflected seed was already contradictory
  seedWithClause lemmasStx?
  let g ← getMainGoal
  g.withContext do
    let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let fuelE := mkNatLit fuel
    -- fast compiled precheck — same search, clean error
    let msg ← evalSynthOutcome
      (← mkAppM ``Search.synthOutcome #[registry, refsExpr, fuelE, ctx])
    unless msg.isEmpty do
      throwError "check!: {msg}\n(continue by hand from `refute_enter` with \
`chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)"
    let planE ← mkAppM ``Search.synthPlan #[registry, refsExpr, fuelE, ctx]
    let hchkTy ← mkEq (← mkAppM ``checkPlan #[registry, refsExpr, ctx, planE])
      (mkConst ``Bool.true)
    let hchkM ← mkFreshExprMVar hchkTy
    nativeDischarge "check!" hchkM.mvarId!
    g.assign (← mkAppM ``checkPlan_sound
      #[registry, refsExpr, .fvar htr, .fvar hfu, planE, ctx, hchkM])
    replaceMainGoal []

/-- `refute!`: the native finisher for an **interactive leaf** — what `check!` is for a
whole property.  Seed the lemmas (the `with` clause's, else the registry's `DefaultLemmas`; not
those the leaf already holds) into the leaf, as `certify_leaf` does, synthesize a plan for the
resulting context (compiled precheck first, clean error on failure) and discharge the leaf via
`native_decide` acceptance + `checkPlan_sound`.  The workhorse of mixed-mode proofs: guide the
interesting steps by name, then `refute!` closes the remaining branch in seconds. -/
def refuteNativeCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  seedWithClause lemmasStx?
  let g ← getMainGoal
  g.withContext do
    let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let fuelE := mkNatLit fuel
    let msg ← evalSynthOutcome
      (← mkAppM ``Search.synthOutcome #[registry, refsExpr, fuelE, ctx])
    unless msg.isEmpty do
      throwError "refute!: {msg}"
    let planE ← mkAppM ``Search.synthPlan #[registry, refsExpr, fuelE, ctx]
    let hchkTy ← mkEq (← mkAppM ``checkPlan #[registry, refsExpr, ctx, planE])
      (mkConst ``Bool.true)
    let hchkM ← mkFreshExprMVar hchkTy
    nativeDischarge "refute!" hchkM.mvarId!
    g.assign (← mkAppM ``checkPlan_sound
      #[registry, refsExpr, .fvar htr, .fvar hfu, planE, ctx, hchkM])
  replaceMainGoal []

/-- `check? [fuel] [using refs] [with lemmas]`: reflect the goal, seed the lemmas, synthesize in
the kernel and check the plan there. -/
def checkSynthCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  refuteEnterCore refsStx?
  if (← getGoals).isEmpty then return   -- the reflected seed was already contradictory
  seedWithClause lemmasStx?
  let g ← getMainGoal
  g.withContext do
    let (_sig, registry, _dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let fuelE := mkNatLit fuel
    -- fast compiled precheck — the same search the kernel will run — which also picks the pass
    let pass ← match ← evalSynthPass
        (← mkAppM ``Search.synthPass #[registry, refsExpr, fuelE, ctx]) with
      | .ok i => pure i
      | .error msg =>
        throwError "check?: {msg}\n(continue by hand from `refute_enter` with \
`chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)"
    -- kernel synthesis on that pass alone, then the verified checker
    let memo ← mkAppM ``Search.passMemo #[ctx, mkNatLit pass]
    let resV ← kernelWhnf
      (← mkAppM ``Search.goGreedyKernel #[registry, refsExpr, fuelE, ctx, memo])
    match_expr resV with
    | Except.ok _ _ plan =>
        dischargeWithPlan g registry ctx htr hfu refsExpr plan
        replaceMainGoal []
    | Except.error _ _ e =>
        match_expr (← whnfR e) with
        | Search.SearchError.missingSource _ F =>
            throwError "check?: no source refinement engages for the attacker \
fact{indentExpr F}\nadd one (or extend the context so its guard fires) and pass it via `using`."
        | _ =>
            throwError "check?: search exhausted at fuel {fuel} — raise the bound \
(`check? {fuel * 2}`) or continue by hand from `refute_enter`."
    | _ =>
        throwError "check?: kernel search stuck (fuel {fuel}){indentExpr resV}"

/-! ## Tactic surface -/

elab "refute_enter" : tactic => refuteEnterCore none
elab "refute_enter " "using " refsStx:term : tactic => refuteEnterCore (some refsStx.raw)

elab "rstep " rStx:term : tactic => rstepCore rStx none
elab "rstep " rStx:term " using " refsStx:term : tactic => rstepCore rStx (some refsStx.raw)

elab "rclose" : tactic => rcloseCore none
elab "rclose " "using " refsStx:term : tactic => rcloseCore (some refsStx.raw)

elab "realize" : tactic => leafPreludeStx
elab "realize!" : tactic => do
  leafPreludeStx
  unless (← getGoals).isEmpty do leafCloserStx

elab "chase" : tactic => chaseCore none
elab "chase " "using " refsStx:term : tactic => chaseCore (some refsStx.raw)

elab "close_suffix" : tactic => closeSuffixCore none
elab "close_suffix " "using " refsStx:term : tactic => closeSuffixCore (some refsStx.raw)

elab "refute" : tactic => refuteCore none
elab "refute " "using " refsStx:term : tactic => refuteCore (some refsStx.raw)

-- The name/index arguments are `colGt`-guarded (like core's `intro`): a
-- following line's tactic is never mistaken for a fact-name argument.
elab (priority := high) "chase " "using " refsStx:term : tactic =>
  chaseCore (some refsStx.raw)
elab "chase " f:(colGt ident) : tactic => chaseNamedCore f none none
elab "chase " f:(colGt ident) n:(colGt num) : tactic => chaseNamedCore f (some n.getNat) none
elab "chase " f:(colGt ident) " using " refsStx:term : tactic =>
  chaseNamedCore f none (some refsStx.raw)
elab "chase " f:(colGt ident) n:(colGt num) " using " refsStx:term : tactic =>
  chaseNamedCore f (some n.getNat) (some refsStx.raw)

elab "origin " a:(colGt ident) : tactic => originNamedCore a none none
elab "origin " a:(colGt ident) n:(colGt num) : tactic => originNamedCore a (some n.getNat) none
elab "origin " a:(colGt ident) " using " refsStx:term : tactic =>
  originNamedCore a none (some refsStx.raw)
elab "origin " a:(colGt ident) n:(colGt num) " using " refsStx:term : tactic =>
  originNamedCore a (some n.getNat) (some refsStx.raw)

elab "collide " n:(colGt num) : tactic => collideCore n.getNat none
elab "collide " n:(colGt num) " using " refsStx:term : tactic =>
  collideCore n.getNat (some refsStx.raw)

elab "saturate" : tactic => closeSuffixCore none
elab "saturate " "using " refsStx:term : tactic => closeSuffixCore (some refsStx.raw)

-- `check?`, `check!` and `refute!` take `[fuel] [using refs] [with lemmas]`, as `certify` does;
-- without `with` they seed the registry's `DefaultLemmas`.
elab "check?" : tactic => checkSynthCore none
elab "check?" " using " refsStx:term : tactic => checkSynthCore (some refsStx.raw)
elab "check?" fuel:num : tactic => checkSynthCore none fuel.getNat
elab "check?" fuel:num " using " refsStx:term : tactic =>
  checkSynthCore (some refsStx.raw) fuel.getNat
elab "check?" " with " ls:term : tactic => checkSynthCore none 26 (some ls.raw)
elab "check?" fuel:num " with " ls:term : tactic =>
  checkSynthCore none fuel.getNat (some ls.raw)
elab "check?" " using " refsStx:term " with " ls:term : tactic =>
  checkSynthCore (some refsStx.raw) 26 (some ls.raw)
elab "check?" fuel:num " using " refsStx:term " with " ls:term : tactic =>
  checkSynthCore (some refsStx.raw) fuel.getNat (some ls.raw)

elab "refute!" : tactic => refuteNativeCore none
elab "refute!" " using " refsStx:term : tactic => refuteNativeCore (some refsStx.raw)
elab "refute!" fuel:num : tactic => refuteNativeCore none fuel.getNat
elab "refute!" fuel:num " using " refsStx:term : tactic =>
  refuteNativeCore (some refsStx.raw) fuel.getNat
elab "refute!" " with " ls:term : tactic => refuteNativeCore none 26 (some ls.raw)
elab "refute!" fuel:num " with " ls:term : tactic =>
  refuteNativeCore none fuel.getNat (some ls.raw)
elab "refute!" " using " refsStx:term " with " ls:term : tactic =>
  refuteNativeCore (some refsStx.raw) 26 (some ls.raw)
elab "refute!" fuel:num " using " refsStx:term " with " ls:term : tactic =>
  refuteNativeCore (some refsStx.raw) fuel.getNat (some ls.raw)

elab "check!" : tactic => checkSynthNativeCore none
elab "check!" " using " refsStx:term : tactic => checkSynthNativeCore (some refsStx.raw)
elab "check!" fuel:num : tactic => checkSynthNativeCore none fuel.getNat
elab "check!" fuel:num " using " refsStx:term : tactic =>
  checkSynthNativeCore (some refsStx.raw) fuel.getNat
elab "check!" " with " ls:term : tactic => checkSynthNativeCore none 26 (some ls.raw)
elab "check!" fuel:num " with " ls:term : tactic =>
  checkSynthNativeCore none fuel.getNat (some ls.raw)
elab "check!" " using " refsStx:term " with " ls:term : tactic =>
  checkSynthNativeCore (some refsStx.raw) 26 (some ls.raw)
elab "check!" fuel:num " using " refsStx:term " with " ls:term : tactic =>
  checkSynthNativeCore (some refsStx.raw) fuel.getNat (some ls.raw)

/-! ## `certify` — synthesize in the elaborator, verify in the kernel

`check?` runs the search *in the kernel*, which evaluates every candidate
reduction it considers (≈13× the checker work of the plan it finally emits) as
allocated terms — minutes, then memory.  `check!` runs it compiled but leaves
the plan symbolic, so `native_decide` evaluates `checkPlan … (synthPlan …)`:
the search sits inside the trusted evaluation, and the proof carries
`ofReduceBool`.

`certify` does neither.  The search runs compiled **during elaboration**, where
computation leaves no trace in the proof term, and hands over only its result: the
plan, encoded as signature-independent data (`Checker.PlanD`) and rebuilt below as a
literal term, which the kernel checks with the same verified `checkPlan`.  Fast
search, kernel-checked result, and the axioms of an ordinary proof. -/

/-- With `certify.reportPass`, `certify` and `certify_leaf` report which of the search's passes
(`Search.searchPasses`) found the plan. -/
register_option certify.reportPass : Bool := {
  defValue := false
  descr := "report which pass of the plan search found the plan certify checks"
}

private unsafe def evalPlanReportImpl (e : Expr) :
    MetaM (Except String (Nat × Checker.PlanD)) := do
  evalExpr (Except String (Nat × Checker.PlanD))
    (← mkAppM ``Except
      #[mkConst ``String, ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Checker.PlanD]]) e

@[implemented_by evalPlanReportImpl]
private def evalPlanReport (_e : Expr) : MetaM (Except String (Nat × Checker.PlanD)) :=
  return .error "not evaluated"

/-! ## Rebuilding the plan as a term

The transported `PlanD` is decoded **here**, in the elaborator, into a literal
`Plan Sig` — the same shape a hand-written plan in a source file has.  Decoding
inside the checked expression instead would hand the kernel a suspended
computation rather than a value, and every structural inspection `checkPlan`
makes would re-reduce it (measured: 10 s becomes minutes).

Protocol symbols are the one part a meta-program cannot spell: they are
recovered by evaluating one table lookup per *distinct* symbol
(`sig.funSymbols[i]?`, `factSyms registry [i]?`, …) and caching the resulting
constructor term. -/

private def natE (n : Nat) : Expr := mkNatLit n

private def listE (ty : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkAppN (mkConst ``List.cons [levelZero]) #[ty, e, acc])
    (mkApp (mkConst ``List.nil [levelZero]) ty)

/-- Symbol tables, resolved once per index and cached. -/
private structure SymCtx where
  tacticName : String
  sig : Expr
  actionSig : Expr
  tsig : Expr
  funs : Expr
  facts : Expr
  actions : Expr
  cache : IO.Ref (Std.HashMap (Nat × Nat) Expr)

/-- Resolve `tbl[i]?` to the constructor it denotes. -/
private def symAt (sc : SymCtx) (tag : Nat) (tbl : Expr) (i : Nat) : MetaM Expr := do
  if let some e := (← sc.cache.get)[(tag, i)]? then return e
  -- `tbl.drop i |>.head?` avoids naming a `List.get?`-style accessor
  let v ← kernelWhnf (← mkAppM ``List.head? #[← mkAppM ``List.drop #[natE i, tbl]])
  match_expr v with
  | Option.some _ x =>
      sc.cache.modify (·.insert (tag, i) x)
      return x
  | _ => throwError "{sc.tacticName}: symbol {i} is not in the registry's table"

private def timeE (n : Nat) : Expr := mkApp (mkConst ``TimeMetaId.mk) (natE n)
private def termIdE (n : Nat) : Expr := mkApp (mkConst ``TermMetaId.mk) (natE n)

private partial def termE (sc : SymCtx) : Checker.TermD → MetaM Expr
  | .fresh n => return mkAppN (mkConst ``GTerm.fresh) #[sc.tsig, natE n]
  | .const s => return mkAppN (mkConst ``GTerm.const) #[sc.tsig, mkStrLit s]
  | .func f args => do
      let fE ← symAt sc 0 sc.funs f
      let asE ← args.mapM (termE sc)
      return mkAppN (mkConst ``GTerm.func)
        #[sc.tsig, fE, listE (mkApp (mkConst ``GTerm) sc.tsig) asE]

private partial def patE (sc : SymCtx) : Checker.PatD → MetaM Expr
  | .metaVar n => return mkAppN (mkConst ``GTermPattern.metaVar) #[sc.tsig, termIdE n]
  | .concrete t => do
      return mkAppN (mkConst ``GTermPattern.concrete) #[sc.tsig, ← termE sc t]
  | .func f args => do
      let fE ← symAt sc 0 sc.funs f
      let asE ← args.mapM (patE sc)
      return mkAppN (mkConst ``GTermPattern.func)
        #[sc.tsig, fE, listE (mkApp (mkConst ``GTermPattern) sc.tsig) asE]

private def patsE (sc : SymCtx) (ps : List Checker.PatD) : MetaM Expr := do
  return listE (mkApp (mkConst ``GTermPattern) sc.tsig) (← ps.mapM (patE sc))

private def factE (sc : SymCtx) : Checker.FactD → MetaM Expr
  | .In t => do return mkAppN (mkConst ``GFactPattern.In) #[sc.sig, ← patE sc t]
  | .Out t => do return mkAppN (mkConst ``GFactPattern.Out) #[sc.sig, ← patE sc t]
  | .Fr t => do return mkAppN (mkConst ``GFactPattern.Fr) #[sc.sig, ← patE sc t]
  | .KD t => do return mkAppN (mkConst ``GFactPattern.KD) #[sc.sig, ← patE sc t]
  | .KU t => do return mkAppN (mkConst ``GFactPattern.KU) #[sc.sig, ← patE sc t]
  | .proto s args => do
      return mkAppN (mkConst ``GFactPattern.ProtoFact)
        #[sc.sig, ← symAt sc 1 sc.facts s, ← patsE sc args]

private def actE (sc : SymCtx) : Checker.ActD → MetaM Expr
  | .fresh t => do return mkAppN (mkConst ``GActionPattern.Fresh) #[sc.actionSig, ← patE sc t]
  | .k t => do return mkAppN (mkConst ``GActionPattern.K) #[sc.actionSig, ← patE sc t]
  | .ku t => do return mkAppN (mkConst ``GActionPattern.KU) #[sc.actionSig, ← patE sc t]
  | .proto a args => do
      return mkAppN (mkConst ``GActionPattern.ProtoAction)
        #[sc.actionSig, ← symAt sc 2 sc.actions a, ← patsE sc args]

private def atomE (sc : SymCtx) : Checker.AtomD → MetaM Expr
  | .action A i => do
      return mkAppN (mkConst ``FormulaAtom.action) #[sc.sig, ← actE sc A, timeE i]
  | .tLt a b => return mkAppN (mkConst ``FormulaAtom.tLt) #[sc.sig, timeE a, timeE b]
  | .tEq a b => return mkAppN (mkConst ``FormulaAtom.tEq) #[sc.sig, timeE a, timeE b]
  | .mEq a b => do
      return mkAppN (mkConst ``FormulaAtom.mEq) #[sc.sig, ← patE sc a, ← patE sc b]

private def sortE : Nat → Expr
  | 0 => mkConst ``VarSort.msg
  | 1 => mkConst ``VarSort.fresh
  | _ => mkConst ``VarSort.pub

private partial def fmlE (sc : SymCtx) : Checker.FmlD → MetaM Expr
  | .tt => return mkApp (mkConst ``NNFFormula.tt) sc.sig
  | .ff => return mkApp (mkConst ``NNFFormula.ff) sc.sig
  | .atom pos a => do
      return mkAppN (mkConst ``NNFFormula.atom)
        #[sc.sig, mkConst (if pos then ``Bool.true else ``Bool.false), ← atomE sc a]
  | .and f g => do
      return mkAppN (mkConst ``NNFFormula.and) #[sc.sig, ← fmlE sc f, ← fmlE sc g]
  | .or f g => do
      return mkAppN (mkConst ``NNFFormula.or) #[sc.sig, ← fmlE sc f, ← fmlE sc g]
  | .allM s x f => do
      return mkAppN (mkConst ``NNFFormula.allM) #[sc.sig, sortE s, termIdE x, ← fmlE sc f]
  | .exM s x f => do
      return mkAppN (mkConst ``NNFFormula.exM) #[sc.sig, sortE s, termIdE x, ← fmlE sc f]
  | .allT i f => do
      return mkAppN (mkConst ``NNFFormula.allT) #[sc.sig, timeE i, ← fmlE sc f]
  | .exT i f => do
      return mkAppN (mkConst ``NNFFormula.exT) #[sc.sig, timeE i, ← fmlE sc f]

private def redE (sc : SymCtx) : Checker.RedD → MetaM Expr
  | .producer F => do return mkAppN (mkConst ``Reduction.producer) #[sc.sig, ← factE sc F]
  | .consumes A L off => do
      return mkAppN (mkConst ``Reduction.consumes)
        #[sc.sig, ← actE sc A, ← factE sc L, natE off]
  | .actionOrigin A => do
      return mkAppN (mkConst ``Reduction.actionOrigin) #[sc.sig, ← actE sc A]
  | .freshUnique n => do
      return mkAppN (mkConst ``Reduction.freshUnique) #[sc.sig, ← patE sc n]
  | .openExistsAction f => do
      return mkAppN (mkConst ``Reduction.openExistsAction) #[sc.sig, ← fmlE sc f]
  | .decomposeFormula f => do
      return mkAppN (mkConst ``Reduction.decomposeFormula) #[sc.sig, ← fmlE sc f]
  | .stepActionEq a b => do
      return mkAppN (mkConst ``Reduction.stepActionEq) #[sc.sig, ← actE sc a, ← actE sc b]
  | .rewriteObserved A s d => do
      return mkAppN (mkConst ``Reduction.rewriteObserved)
        #[sc.sig, ← actE sc A, ← patE sc s, ← patE sc d]
  | .rewriteFact F s d => do
      return mkAppN (mkConst ``Reduction.rewriteFact)
        #[sc.sig, ← factE sc F, ← patE sc s, ← patE sc d]
  | .decomposeTermEq a b => do
      return mkAppN (mkConst ``Reduction.decomposeTermEq) #[sc.sig, ← patE sc a, ← patE sc b]
  | .openExistsFormula f => do
      return mkAppN (mkConst ``Reduction.openExistsFormula) #[sc.sig, ← fmlE sc f]
  | .chainUnique A n chain off => do
      let cs ← chain.mapM (factE sc)
      return mkAppN (mkConst ``Reduction.chainUnique)
        #[sc.sig, ← actE sc A, ← patE sc n,
          listE (mkApp (mkConst ``GFactPattern) sc.sig) cs, natE off]
  | .actionOriginAt A slot => do
      return mkAppN (mkConst ``Reduction.actionOriginAt) #[sc.sig, ← actE sc A, timeE slot]
  | .splitEq a b => do
      return mkAppN (mkConst ``Reduction.splitEq) #[sc.sig, termIdE a, termIdE b]
  | .consumerCollide n chain off => do
      let cs ← chain.mapM (factE sc)
      return mkAppN (mkConst ``Reduction.consumerCollide)
        #[sc.sig, ← patE sc n, listE (mkApp (mkConst ``GFactPattern) sc.sig) cs, natE off]
  | .splitAtoms l r => do
      return mkAppN (mkConst ``Reduction.splitAtoms) #[sc.sig, ← patE sc l, ← patE sc r]
  | .conclusionEq F G s t => do
      return mkAppN (mkConst ``Reduction.conclusionEq)
        #[sc.sig, ← factE sc F, ← factE sc G, timeE s, timeE t]
  | .instantiate φ σ ρ => do
      let patTy := mkApp (mkConst ``GProtocolSignature.GTermPattern) sc.sig
      let bindTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TermMetaId) patTy
      let slotTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TimeMetaId) (mkConst ``TimeMetaId)
      let σE ← σ.mapM fun (m, p) => do
        return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TermMetaId) patTy (termIdE m)
          (← patE sc p)
      let ρE := ρ.map fun (i, s) =>
        mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TimeMetaId) (mkConst ``TimeMetaId)
          (timeE i) (timeE s)
      return mkAppN (mkConst ``Reduction.instantiate)
        #[sc.sig, ← fmlE sc φ, listE bindTy σE, listE slotTy ρE]
  | .openExistsMsg φ => do
      return mkAppN (mkConst ``Reduction.openExistsMsg) #[sc.sig, ← fmlE sc φ]
  | .kuLog t s => do
      return mkAppN (mkConst ``Reduction.kuLog) #[sc.sig, ← patE sc t, timeE s]
  | .kuFact t j => do
      return mkAppN (mkConst ``Reduction.kuFact) #[sc.sig, ← patE sc t, timeE j]
  | .inLog t s => do
      return mkAppN (mkConst ``Reduction.inLog) #[sc.sig, ← patE sc t, timeE s]

private partial def planE (sc : SymCtx) : Checker.PlanD → MetaM Expr
  | .close => return mkAppN (mkConst ``Plan.close) #[sc.sig, mkConst ``Closer.contra]
  | .reduce r cases => do
      let cs ← cases.mapM (planE sc)
      return mkAppN (mkConst ``Plan.reduce)
        #[sc.sig, ← redE sc r, listE (mkApp (mkConst ``Plan) sc.sig) cs]

/-- Shared back half of `certify` and `certify_leaf`: synthesize from the current
interactive leaf, reify the result as a literal plan, and let the kernel check it. -/
private def certifyCurrentLeafCore (tacticName failureHint : String)
    (refsStx? : Option Syntax) (fuel : Nat) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let fuelE := mkNatLit fuel
    -- the search runs compiled, here in the elaborator: no axiom, no kernel work; a failure
    -- is reported from the search's own passes, not from another search
    let raise := toExpr s!"`{tacticName} {fuel * 2}`"
    let (pass, planD) ← match ← evalPlanReport
        (← mkAppM ``Search.synthPlanReport #[registry, refsExpr, fuelE, ctx, raise]) with
      | .ok r => pure r
      | .error msg => throwError "{tacticName}: {msg}\n{failureHint}"
    if certify.reportPass.get (← getOptions) then
      logInfo m!"{tacticName}: pass {pass + 1} of the plan search found the plan"
    let actionSig := mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig
    let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature) actionSig
    let sc : SymCtx := {
      tacticName, sig, actionSig, tsig
      funs := mkApp (mkConst ``GTermSignature.funSymbols)
        tsig
      facts := mkAppN (mkConst ``Checker.factSyms) #[sig, registry]
      actions := mkAppN (mkConst ``Checker.actionSyms) #[sig, registry]
      cache := ← IO.mkRef {} }
    let planExpr ← planE sc planD
    -- Discharge exactly as a stored plan would be: `rfl`, whose type forces the
    -- kernel — and only the kernel — to evaluate `checkPlan … ≡ true`.
    -- (`mkDecideProof` would run the same computation through Meta whnf first,
    -- allocating an `Expr` per reduction step.)
    let hchk := mkApp2 (mkConst ``Eq.refl [levelOne]) (mkConst ``Bool) (mkConst ``Bool.true)
    g.assign (mkAppN (mkConst ``checkPlan_sound)
      #[sig, registry, refsExpr, dt, .fvar htr, .fvar hfu, planExpr, ctx, hchk])
  replaceMainGoal []

/-- `certify_leaf [fuel] [using refs] [with lemmas]` — seed the lemmas into the current
interactive leaf (the registry's `DefaultLemmas` without a `with` clause; not those the leaf
already holds), run compiled, untrusted plan search from it, then verify the emitted plan in the
kernel. -/
def certifyLeafCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  seedWithClause lemmasStx?
  certifyCurrentLeafCore "certify_leaf"
    "(continue by hand from this leaf with `steps?`/`chase`/`origin`.)" refsStx? fuel

/-- `certify [fuel] [using refs] [with lemmas]` — seed the lemmas (the registry's
`DefaultLemmas` without a `with` clause), synthesize compiled, verify in the kernel. -/
def certifyCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  refuteEnterCore refsStx?
  if (← getGoals).isEmpty then return
  seedWithClause lemmasStx?
  certifyCurrentLeafCore "certify"
    "(continue by hand from `refute_enter` with `steps?`/`chase`/`origin`.)" refsStx? fuel

elab "certify_leaf" : tactic => certifyLeafCore none
elab "certify_leaf" " using " refsStx:term : tactic => certifyLeafCore (some refsStx.raw)
elab "certify_leaf" fuel:num : tactic => certifyLeafCore none fuel.getNat
elab "certify_leaf" fuel:num " using " refsStx:term : tactic =>
  certifyLeafCore (some refsStx.raw) fuel.getNat
elab "certify_leaf" " with " ls:term : tactic => certifyLeafCore none 26 (some ls.raw)
elab "certify_leaf" fuel:num " with " ls:term : tactic =>
  certifyLeafCore none fuel.getNat (some ls.raw)
elab "certify_leaf" " using " refsStx:term " with " ls:term : tactic =>
  certifyLeafCore (some refsStx.raw) 26 (some ls.raw)
elab "certify_leaf" fuel:num " using " refsStx:term " with " ls:term : tactic =>
  certifyLeafCore (some refsStx.raw) fuel.getNat (some ls.raw)

elab "certify" : tactic => certifyCore none
elab "certify" " using " refsStx:term : tactic => certifyCore (some refsStx.raw)
elab "certify" fuel:num : tactic => certifyCore none fuel.getNat
elab "certify" " with " ls:term : tactic => certifyCore none 26 (some ls.raw)
elab "certify" fuel:num " with " ls:term : tactic => certifyCore none fuel.getNat (some ls.raw)
elab "certify" " using " refsStx:term " with " ls:term : tactic =>
  certifyCore (some refsStx.raw) 26 (some ls.raw)
elab "certify" fuel:num " using " refsStx:term " with " ls:term : tactic =>
  certifyCore (some refsStx.raw) fuel.getNat (some ls.raw)
elab "certify" fuel:num " using " refsStx:term : tactic =>
  certifyCore (some refsStx.raw) fuel.getNat

end TamaleanCore.Refutation.Interactive
