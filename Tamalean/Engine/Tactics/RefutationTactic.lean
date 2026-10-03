import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Engine.Proof.Checker.RedundancyChecker

/-!
# `check`: prove a `tamarinProperty` via the verified `checkPlan_sound`

`check planTerm` discharges a `tamarinProperty` goal by **reflecting** it into a
seeded constraint context and applying the verified Phase-B function checker
`checkPlan_sound` + `decide` — eliminating the per-proof boilerplate (the `set qv`,
the `pat.eval qv = …` rewrites, the seed context, and the `CtxRealized`
realisation).  Rather than *interpreting* the plan interactively, `check` builds a
kernel proof term whose correctness rests entirely on `checkPlan_sound`.

It is built **MetaM-native**: the seed `Ctx`, the `iv : TimeValuation`, the
`CtxRealized` witness (via `List.forall_mem_cons`), the `not_exists` transport, the
`Classical.byContradiction` wrapper, and the `checkPlan_sound` application are all
constructed as `Expr`s and `assign`ed.  The only localized tactic is `proveEvalEq`,
a `simp` sub-lemma for each `pat.eval qv = <observed>` equation.

Bare `check planTerm` resolves the registry's registered `DefaultSources`
instance — the conservative `[]` (hence `rawSources`) via the low-priority
blanket instance until a protocol registers its own list.  `check planTerm
using refs` supplies exactly `refs` instead; producer queries not matched by
any schema always fall back to `rawSources`.

The plan-term reflection helpers it runs on (`collectObsPatterns`/`buildReplayQv`/
`collectActionBinds`/`rewriteWith`/`getListExprs`) are defined below; they used to
be shared with the `replay` interpreter, which has been retired.  The complete
consequent is reflected to a `TraceFormula`, negated by `TraceFormula.toNNF false`,
and inserted as one formula constraint.  Consequently, logical case splitting is
recorded explicitly by `decomposeFormula` nodes in the supplied plan instead of
being performed ad hoc by this tactic.

The antecedent's actions are seeded as observations, and its other conjuncts — message
equalities (modulo the theory), timepoint orderings, negations — are reflected like the
consequent and seeded as formulas.  Its timepoint equalities are solved first, by
substitution, as Tamarin solves an equation between temporal variables: each distinct timepoint
has one slot (`prepareAntecedent`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core
open Lean Lean.Meta Lean.Elab.Tactic Lean.Elab.Term

-- ----------------------------------------------------------------------------
-- Plan-term reading helpers
--
-- These `Expr`-level reflection helpers were the shared front end of the retired
-- `replay` interpreter and this tactic; `check` is now their only consumer, so
-- they live here.
-- ----------------------------------------------------------------------------

/-- Destructure a concrete `List` literal `Expr` into its element `Expr`s. -/
partial def getListExprs (e : Expr) : MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.cons, #[_, a, tl]) => return #[a] ++ (← getListExprs tl)
  | (``List.nil, _) => return #[]
  | _ => throwError "check: expected a concrete list{indentExpr e}"

/-- Pre-order collect the *observation* action patterns of a plan — the `A` of
each `consumes`, `actionOrigin` and `actionOriginAt` reduction.  These are matched against the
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
      | (``Refutation.Reduction.actionOriginAt, ra) =>
        pure (acc.push (← reduce ra[ra.size - 2]!))
      | _ => pure acc
    let mut acc := acc
    for s in ← getListExprs cases do
      acc ← collectObsPatterns s acc
    return acc
  | _ => return acc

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
    | none => throwError "check: non-literal meta index{indentExpr idExpr}"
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

/-- Rewrite the type of `h` along `heq : lhs = rhs`, returning a proof of the
rewritten type. -/
def rewriteWith (g : MVarId) (h heq : Expr) : MetaM Expr := g.withContext do
  let r ← g.rewrite (← inferType h) heq
  mkAppM ``Eq.mp #[r.eqProof, h]

/-- Run a `MetaM` action with the elaborator limits lifted: plan-spine
evaluation is the same computation the kernel performs for `check`'s `decide`,
so heartbeats are not a meaningful budget for it.  (`withOptions` cannot do
this — both limits are cached in `Core.Context` when elaboration starts.) -/
def unlimited (act : MetaM α) : MetaM α :=
  withTheReader Core.Context
    (fun ctx => { ctx with maxHeartbeats := 0, maxRecDepth := 10000 }) act

/-- Weak-head normalization through the **kernel's** reducer.  The Meta
evaluator allocates (and caches) an `Expr` per reduction step, which on
checker-evaluation workloads costs gigabytes; the kernel runs the same
computation in native code.  Falls back to the Meta evaluator only if the
kernel raises (e.g. an over-deep recursion it cannot resume). -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e' => pure e'
  | .error _ => unlimited <| whnf e

/-- Reflect a concrete `GTerm` `Expr` into a `GTermPattern` `Expr`, matching
against the recovered bindings `binds : metaId ↦ term`: a sub-term defeq to a
bound term becomes the corresponding `.metaVar`; a `GTerm.func` recurses
structurally; anything else is `.concrete`.  The match is by definitional equality against
the bound terms, so the reflected pattern evaluates back to the original term under `qv`. -/
private partial def reflectTermPat (tsig : Expr) (binds : Array (Nat × Expr)) (e : Expr) :
    MetaM Expr := do
  -- a sub-term that *is* one of the bound terms reflects to its meta variable
  for (k, t) in binds do
    if ← isDefEq e t then
      let mid ← mkAppM ``TermMetaId.mk #[mkNatLit k]
      return ← mkAppOptM ``GTermPattern.metaVar #[some tsig, some mid]
  match (← whnf e).getAppFnArgs with
  | (``GTerm.func, #[_, f, args]) =>
    let elems ← getListExprs args
    let pats ← elems.mapM (reflectTermPat tsig binds)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GTermPattern.func #[some tsig, some f, some patList]
  | _ => mkAppM ``GTermPattern.concrete #[e]

/-- Reflect a concrete `GAction` `Expr` into a `GActionPattern` `Expr`, matching
its argument terms against `binds` (`reflectTermPat`).  Used to turn the negated
reachability consequent's action `C` into a pattern `Cpat` with `Cpat.eval qv = C`. -/
private def reflectActionPat (sig tsig : Expr) (binds : Array (Nat × Expr)) (e : Expr) :
    MetaM Expr := do
  let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
  match (← whnf e).getAppFnArgs with
  | (``GAction.Fresh, #[_, t]) =>
    mkAppOptM ``GActionPattern.Fresh #[some actionSig, some (← reflectTermPat tsig binds t)]
  | (``GAction.K, #[_, t]) =>
    mkAppOptM ``GActionPattern.K #[some actionSig, some (← reflectTermPat tsig binds t)]
  | (``GAction.KU, #[_, t]) =>
    mkAppOptM ``GActionPattern.KU #[some actionSig, some (← reflectTermPat tsig binds t)]
  | (``GAction.ProtoAction, #[_, a, args]) =>
    let elems ← getListExprs args
    let pats ← elems.mapM (reflectTermPat tsig binds)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GActionPattern.ProtoAction #[some actionSig, some a, some patList]
  | _ => throwError "check: unsupported consequent action{indentExpr e}"

/-- Prove `pat.eval qv = observed` (an `eval` equation) by discharging a fresh
metavariable with `simp` — the *only* localized tactic in `check`, used as a
sub-lemma for each observation the plan's `consumes`/`actionOrigin` reductions
name.  Returns the proof. -/
private def proveEvalEq (lhs observed : Expr) : MetaM Expr := do
  let goalTy ← mkEq lhs observed
  let mv ← mkFreshExprMVar goalTy
  let (rem, _) ← Lean.Elab.runTactic mv.mvarId!
    (← `(tactic| simp [GActionPattern.eval, GFactPattern.eval, GTermPattern.eval, List.getD,
      TermValuation.set]))
  unless rem.isEmpty do
    throwError "check: could not prove the eval equation{indentExpr goalTy}"
  instantiateMVars mv

/-- Build the seed `Ctx` (constraint `List`) Expr from the `observed` constraints
(slots `⟨0⟩ … ⟨n-1⟩`) and the consequent `tail` constraint. -/
private def mkSeedCtx (sig : Expr) (obsCons : Array Expr) (tail : Expr) : MetaM Expr := do
  let cTy ← mkAppM ``Constraint #[sig]
  mkListLit cTy (obsCons.toList ++ [tail])

/-- Build `iv : TimeValuation = fun s => [tp₀, …].getD s.val 0`, a `TimeMetaId → Nat`
mapping slot `k` to the `k`-th recorded antecedent timepoint. -/
private def mkIv (timepoints : Array Expr) : MetaM Expr := do
  let tpList ← mkListLit (mkConst ``Nat) timepoints.toList
  withLocalDeclD `s (mkConst ``TimeMetaId) fun sVar => do
    let sVal ← mkAppM ``TimeMetaId.val #[sVar]
    mkLambdaFVars #[sVar] (← mkAppM ``List.getD #[tpList, sVal, mkNatLit 0])

/-- Split an actual antecedent hypothesis into its conjunction leaves.  The
number of leaves comes from the shallow property, not from the plan: a plan may
legitimately contain `consumes`/`actionOrigin` reductions for observations that
were introduced by earlier reductions rather than supplied by the antecedent. -/
private partial def splitAntecedent (g : MVarId) (h : Expr) : MetaM (Array Expr) :=
  g.withContext do
    match (← whnfR (← inferType h)).getAppFnArgs with
    | (``And, _) =>
      let l ← mkAppM ``And.left #[h]
      let r ← mkAppM ``And.right #[h]
      return (← splitAntecedent g l) ++ (← splitAntecedent g r)
    | _ => return #[h]

/-- Build the realisation function `∀ c ∈ seed, c.holds registry dt qv iv` from the
per-constraint proofs `pfs` (aligned with `seed`'s elements), nesting
`List.forall_mem_cons.mpr ⟨pf₀, … List.forall_mem_nil⟩`.  Each `pfₖ` is checked to
be defeq to its `holds` obligation (so a defeq proof — e.g. an `observed`'s
rewritten hypothesis after `iv ⟨k⟩` reduces — is accepted). -/
private def mkRealFn (registry dt qv iv seed : Expr) (cons : Array Expr) (pfs : Array Expr) :
    MetaM Expr := do
  -- the predicate `fun c => c.holds registry dt qv iv`
  let cTy ← inferType cons[0]!
  let pred ← withLocalDeclD `c cTy fun cVar => do
    mkLambdaFVars #[cVar]
      (← mkAppM `Tamalean.Core.Refutation.Checker.Constraint.holds #[registry, dt, qv, iv, cVar])
  -- fold from the right: nil, then `forall_mem_cons.mpr ⟨pfₖ, acc⟩`
  let nilPf ← mkAppOptM ``List.forall_mem_nil #[some cTy, some pred]
  let mut acc := nilPf
  let mut tailList ← mkListLit cTy []
  for k in [0:cons.size] do
    let i := cons.size - 1 - k
    let c := cons[i]!
    -- coerce `pfs[i]` to the exact `holds` obligation for `c` (defeq)
    let obl ← mkAppM `Tamalean.Core.Refutation.Checker.Constraint.holds #[registry, dt, qv, iv, c]
    let pf ← do
      let p := pfs[i]!
      unless ← isDefEq (← inferType p) obl do
        throwError "check: realisation proof for constraint{indentExpr c}\n\
          has type{indentExpr (← inferType p)}\nbut the obligation is{indentExpr obl}"
      mkExpectedTypeHint p obl
    let pair ← mkAppM ``And.intro #[pf, acc]
    let iff ← mkAppOptM ``List.forall_mem_cons #[some cTy, some pred, some c, some tailList]
    acc ← mkAppM ``Iff.mpr #[iff, pair]
    tailList ← mkAppM ``List.cons #[c, tailList]
  -- `acc : ∀ x ∈ seed, pred x`; confirm it matches the seed
  unless ← isDefEq tailList seed do
    throwError "check: rebuilt seed list does not match the constructed seed"
  return acc

/-- Find the abstract time slot corresponding to a shallow `Nat` expression. -/
private def findTimeSlot (times : Array (Expr × Expr)) (e : Expr) : MetaM Expr := do
  for (shallow, slot) in times do
    if ← isDefEq e shallow then return slot
  throwError "check: unbound timepoint in reflected formula{indentExpr e}"

/-- Recognize either the registry-aware action query used by the property DSL or
the lower-level syntactic trace query retained for hand-written propositions. -/
private def actionAtIdxArgs? (registry dt e : Expr) : MetaM (Option (Expr × Expr)) := do
  let parse (e : Expr) : MetaM (Option (Expr × Expr)) := do
    match e.getAppFnArgs with
    | (`Tamalean.Core.GRuleRegistry.actionAtIdx, args) =>
        let reg := args[args.size - 4]!
        let trace := args[args.size - 3]!
        unless (← isDefEq reg registry) && (← isDefEq trace dt) do
          throwError "check: action belongs to an unexpected registry or trace{indentExpr e}"
        pure (some (args[args.size - 2]!, args[args.size - 1]!))
    | (`Tamalean.Core.GDetailedTrace.actionAtIdx, args) =>
        let trace := args[args.size - 3]!
        unless ← isDefEq trace dt do
          throwError "check: action belongs to an unexpected trace{indentExpr e}"
        pure (some (args[args.size - 2]!, args[args.size - 1]!))
    | _ => pure none
  match ← parse e with
  | some result => pure (some result)
  | none => parse (← whnfR e)

/-- The value a **message quantifier** records in the term valuation.

`TraceFormula.evalT`'s `allM`/`exM` clauses read
`∀/∃ t, sort.ok (T.normTerm t) ∧ body.evalT T dt (tv.set x (T.normTerm t)) iv`:
the quantified variable enters the valuation *normalized*.  So in the shallow
goal the bound variable `x` never occurs bare — every occurrence is
`registry.theory.normTerm x` (under the `tv.set` lookup).  Reflection must match
against exactly that expression, otherwise `reflectTermPat` misses the binding
and its `.concrete` fallback captures the telescope-local `x`, which then escapes
its scope.  (Under a syntactic, identity-normalizing theory `normTerm x` reduces
to `x`, so nothing changes for those models.) -/
private def boundMsgValue (registry x : Expr) : MetaM Expr := do
  mkAppM ``GTheory.normTerm #[← mkAppM ``GRuleRegistry.theory #[registry], x]

/-- Guard the scope of a quantifier's local: the reflected body is returned out
of the `lambdaTelescope`/`withLocalDecl` continuation, so it must not mention the
local any more.  Reporting this is the difference between a readable diagnostic
and an `unknown free variable` from the kernel at the end of the declaration. -/
private def ensureAbstracted (quant : String) (xs : Array Expr) (bodyF : Expr) :
    MetaM Unit := do
  for x in xs do
    let .fvar fid := x | pure ()
    if bodyF.containsFVar fid then
      throwError "check: the {quant}-bound variable{indentExpr x}\n\
        still occurs in the reflected body{indentExpr bodyF}\n\
        (reflection did not recognise one of its occurrences, so it has no meta slot)"

/-- The two sides of a message equality modulo the registry's theory, as the interpreter
unfolds `TermEq` (`registry.theory.normTerm a = registry.theory.normTerm b`), or `none`. -/
private def normTermEqSides? (registry lhs rhs : Expr) : MetaM (Option (Expr × Expr)) := do
  match lhs.getAppFnArgs, rhs.getAppFnArgs with
  | (``GTheory.normTerm, #[_, t₁, a]), (``GTheory.normTerm, #[_, t₂, b]) =>
      let theory ← mkAppM ``GRuleRegistry.theory #[registry]
      if (← isDefEq t₁ theory) && (← isDefEq t₂ theory) then return some (a, b)
      return none
  | _, _ => return none

/-- Reflect a shallow trace proposition into the unrestricted deep formula
language.  Bound timepoints receive fresh `TimeMetaId`s; action terms are
reflected through the same term valuation as the antecedent observations. -/
private partial def reflectFormula (sig tsig registry dt : Expr)
    (binds : Array (Nat × Expr))
    (times : Array (Expr × Expr)) (nextTerm nextTime : Nat) (e : Expr) : MetaM Expr := do
  if let some (action, time) ← actionAtIdxArgs? registry dt e then
    let pat ← reflectActionPat sig tsig binds action
    let slot ← findTimeSlot times time
    return ← mkAppOptM ``TraceFormula.action #[some sig, some pat, some slot]
  let e ← whnfR e
  match e.getAppFnArgs with
  | (``True, _) => mkAppOptM ``TraceFormula.tt #[some sig]
  | (``False, _) => mkAppOptM ``TraceFormula.ff #[some sig]
  | (``Not, #[p]) =>
      mkAppOptM ``TraceFormula.neg
        #[some sig, some (← reflectFormula sig tsig registry dt binds times nextTerm nextTime p)]
  | (``And, #[a, b]) =>
      mkAppOptM ``TraceFormula.and #[some sig,
        some (← reflectFormula sig tsig registry dt binds times nextTerm nextTime a),
        some (← reflectFormula sig tsig registry dt binds times nextTerm nextTime b)]
  | (``Or, #[a, b]) =>
      mkAppOptM ``TraceFormula.or #[some sig,
        some (← reflectFormula sig tsig registry dt binds times nextTerm nextTime a),
        some (← reflectFormula sig tsig registry dt binds times nextTerm nextTime b)]
  | (``LT.lt, #[_, _, lhs, rhs]) =>
      mkAppOptM ``TraceFormula.tLt #[some sig,
        some (← findTimeSlot times lhs), some (← findTimeSlot times rhs)]
  | (``LE.le, #[_, _, lhs, rhs]) => do
      -- On `Nat`, `lhs ≤ rhs` is equivalent to `¬(rhs < lhs)`.
      let lt ← mkAppOptM ``TraceFormula.tLt #[some sig,
        some (← findTimeSlot times rhs), some (← findTimeSlot times lhs)]
      mkAppOptM ``TraceFormula.neg #[some sig, some lt]
  | (``Eq, #[ty, lhs, rhs]) =>
      if ← isDefEq ty (mkConst ``Nat) then
        mkAppOptM ``TraceFormula.tEq #[some sig,
          some (← findTimeSlot times lhs), some (← findTimeSlot times rhs)]
      else if let some (l, r) ← normTermEqSides? registry lhs rhs then
        mkAppOptM ``TraceFormula.mEq #[some sig,
          some (← reflectTermPat tsig binds l), some (← reflectTermPat tsig binds r)]
      else
        throwError "check: unsupported equality in trace formula (a message equality is \
          equality modulo the theory, `registry.theory.TermEq a b`){indentExpr e}"
  | (`Tamalean.Core.GTheory.TermEq, #[_, theory, a, b]) =>
      unless ← isDefEq theory (← mkAppM ``GRuleRegistry.theory #[registry]) do
        throwError "check: message equality modulo an unexpected theory{indentExpr e}"
      mkAppOptM ``TraceFormula.mEq #[some sig,
        some (← reflectTermPat tsig binds a), some (← reflectTermPat tsig binds b)]
  | (``Exists, #[dom, lam]) =>
      if ← isDefEq dom (mkConst ``Nat) then
        let slot ← mkAppM ``TimeMetaId.mk #[mkNatLit nextTime]
        lambdaTelescope lam fun xs body => do
          let bodyF ← reflectFormula sig tsig registry dt binds
            (times.push (xs[0]!, slot)) nextTerm (nextTime + 1) body
          ensureAbstracted "∃ (timepoint)" xs bodyF
          mkAppOptM ``TraceFormula.exT #[some sig, some slot, some bodyF]
      else
        let termTy ← mkAppM ``GTerm #[tsig]
        unless ← isDefEq dom termTy do
          throwError "check: unsupported existential quantifier domain{indentExpr dom}"
        let mid ← mkAppM ``TermMetaId.mk #[mkNatLit nextTerm]
        lambdaTelescope lam fun xs body => do
          let bound ← boundMsgValue registry xs[0]!
          let bodyF ← reflectFormula sig tsig registry dt
            (binds.push (nextTerm, bound)) times (nextTerm + 1) nextTime body
          ensureAbstracted "∃ (message)" xs bodyF
          mkAppOptM ``TraceFormula.exM
            #[some sig, some (mkConst ``VarSort.msg), some mid, some bodyF]
  | _ =>
      match e with
      | .forallE _ dom body bi =>
          if body.hasLooseBVar 0 then
            if ← isDefEq dom (mkConst ``Nat) then
              let slot ← mkAppM ``TimeMetaId.mk #[mkNatLit nextTime]
              withLocalDecl `i bi dom fun i => do
                let bodyF ← reflectFormula sig tsig registry dt binds
                  (times.push (i, slot)) nextTerm (nextTime + 1) (body.instantiate1 i)
                ensureAbstracted "∀ (timepoint)" #[i] bodyF
                mkAppOptM ``TraceFormula.allT #[some sig, some slot, some bodyF]
            else
              let termTy ← mkAppM ``GTerm #[tsig]
              unless ← isDefEq dom termTy do
                throwError "check: unsupported universal quantifier domain{indentExpr dom}"
              let mid ← mkAppM ``TermMetaId.mk #[mkNatLit nextTerm]
              withLocalDecl `x bi dom fun x => do
                let bound ← boundMsgValue registry x
                let bodyF ← reflectFormula sig tsig registry dt
                  (binds.push (nextTerm, bound)) times (nextTerm + 1) nextTime
                  (body.instantiate1 x)
                ensureAbstracted "∀ (message)" #[x] bodyF
                mkAppOptM ``TraceFormula.allM
                  #[some sig, some (mkConst ``VarSort.msg), some mid, some bodyF]
          else
            -- A non-dependent `forallE` is implication.
            let lhs ← reflectFormula sig tsig registry dt binds times nextTerm nextTime dom
            let rhs ← reflectFormula sig tsig registry dt binds times nextTerm nextTime body
            mkAppOptM ``TraceFormula.imp #[some sig, some lhs, some rhs]
      | _ => throwError "check: unsupported proposition in trace formula{indentExpr e}"

/-- Prove that theory-aware reflection preserves the shallow proposition. -/
private def proveFormulaEvalIff (registry formula dt qv iv shallow : Expr) : MetaM Expr := do
  let theory ← mkAppM ``GRuleRegistry.theory #[registry]
  let eval ← mkAppM `Tamalean.Core.TraceFormula.evalT #[theory, dt, formula, qv, iv]
  let goalTy ← mkAppM ``Iff #[eval, shallow]
  let mv ← mkFreshExprMVar goalTy
  let (rem, _) ← Lean.Elab.runTactic mv.mvarId!
    (← `(tactic| simp [$(mkCIdent `Tamalean.Core.TraceFormula.evalT):term,
      $(mkCIdent `Tamalean.Core.FormulaAtom.evalT):term,
      $(mkCIdent `Tamalean.Core.GRuleRegistry.actionAtIdx):term,
      GActionPattern.evalT, GActionPattern.eval,
      GTermPattern.evalT, GTermPattern.eval, VarSort.ok, TimeValuation.set,
      TermValuation.set, List.getD, Nat.not_lt,
      $(mkCIdent `Tamalean.Core.GTheory.TermEq):term]))
  unless rem.isEmpty do
    throwError "check: could not prove reflected formula equivalent to the goal\n{indentExpr goalTy}\n\
      remaining:{indentExpr (← rem[0]!.getType)}"
  instantiateMVars mv

/-- Split the antecedent hypothesis into its observations — their proofs, actions and
timepoints, in order — and the proofs of its other conjuncts (message and timepoint
equalities, orderings, negations), in order. -/
private def antecedentLeaves (g : MVarId) (registry dt hAnd : Expr) :
    MetaM (Array Expr × Array Expr × Array Expr × Array Expr) := do
  let mut obs : Array Expr := #[]
  let mut observeds : Array Expr := #[]
  let mut timepoints : Array Expr := #[]
  let mut others : Array Expr := #[]
  for h in ← splitAntecedent g hAnd do
    if let some (action, time) ← actionAtIdxArgs? registry dt (← inferType h) then
      obs := obs.push h
      observeds := observeds.push action
      timepoints := timepoints.push time
    else
      others := others.push h
  return (obs, observeds, timepoints, others)

/-- The antecedent's timepoints: the observations', then every timepoint binder of the
prefix that only its other conjuncts mention, each with the next slot. -/
private def extendTimepoints (binders : Array FVarId) (timepoints others : Array Expr) :
    MetaM (Array Expr) := do
  let mut tps := timepoints
  for h in others do
    let ty ← instantiateMVars (← inferType h)
    for f in binders do
      if ty.containsFVar f && (← isDefEq (← f.getType) (mkConst ``Nat)) then
        unless ← tps.anyM (isDefEq (.fvar f) ·) do
          tps := tps.push (.fvar f)
  return tps

/-- `P` with the solved timepoints `(t, r, t = r)` replaced, in order, by their representatives,
and a proof of `P = P'` (`none` when nothing is replaced). -/
private def substAliases (aliases : Array (Expr × Expr × Expr)) (P : Expr) :
    MetaM (Expr × Option Expr) := do
  let mut cur := P
  let mut pf? : Option Expr := none
  for (t, r, h) in aliases do
    let .fvar tid := t | continue
    if cur.containsFVar tid then
      let next := cur.replaceFVar t r
      let step ← mkExpectedTypeHint (← mkCongrArg (← mkLambdaFVars #[t] cur) h)
        (← mkEq cur next)
      pf? ← match pf? with
        | none => pure (some step)
        | some pf => pure (some (← mkEqTrans pf step))
      cur := next
  return (cur, pf?)

/-- A proof of `P`, transported to the proposition with the solved timepoints replaced. -/
private def transportAliases (aliases : Array (Expr × Expr × Expr)) (h : Expr) :
    MetaM Expr := do
  match (← substAliases aliases (← instantiateMVars (← inferType h))).2 with
  | some pf => mkEqMP pf h
  | none => pure h

/-- The antecedent's timepoint equalities, solved as Tamarin solves an equation between
temporal variables: by substitution.  Each equality `#a = #b` whose sides are still distinct
once the earlier ones are substituted replaces one side by the other everywhere — keeping an
observation's timepoint, and of two, the earlier — and leaves the other conjuncts.  Returns the
substitutions `(t, r, t = r)`, in order, and the conjuncts left. -/
private def timeAliases (obsTimes others : Array Expr) :
    MetaM (Array (Expr × Expr × Expr) × Array Expr) := do
  let mut aliases : Array (Expr × Expr × Expr) := #[]
  let mut rest : Array Expr := #[]
  for h in others do
    -- a timepoint equality between two binders (the modulo-`E` statement may still read them
    -- through the valuation's `if`s, which `whnf` decides)
    let ty ← whnfR (← instantiateMVars (← inferType h))
    let sides? ← match ty.eq? with
      | some (α, a, b) =>
          if ← isDefEq α (mkConst ``Nat) then
            let a ← whnf a
            let b ← whnf b
            pure (if a.isFVar && b.isFVar then some (a, b) else none)
          else pure none
      | none => pure none
    let some (a, b) := sides? | rest := rest.push h
    let eq ← mkEq a b
    let (ty', pf?) ← substAliases aliases eq
    let h ← mkExpectedTypeHint h eq
    let h' ← match pf? with
      | some pf => mkEqMP pf h
      | none => pure h
    let some (_, a, b) := ty'.eq? | throwError "check: a timepoint equality lost its shape"
    if a == b then continue
    let reps ← obsTimes.mapM fun t => return (← substAliases aliases t).1
    let rank := fun (t : Expr) => (reps.findIdx? (· == t)).getD reps.size
    if rank b < rank a then
      aliases := aliases.push (a, b, h')
    else
      aliases := aliases.push (b, a, ← mkEqSymm h')
  return (aliases, rest)

/-- A property's antecedent, ready to be seeded: its observations (proofs, actions and slots),
its other conjuncts, the timepoint each slot stands for, and the timepoint equalities solved by
substitution (`timeAliases`), which every proof here is already transported along. -/
private structure Antecedent where
  obs : Array Expr
  observeds : Array Expr
  obsSlots : Array Nat
  others : Array Expr
  slots : Array Expr
  aliases : Array (Expr × Expr × Expr)

/-- Split the antecedent (`antecedentLeaves`), solve its timepoint equalities (`timeAliases`),
and give each distinct timepoint one slot: the observations' in order, then those only the
other conjuncts mention (`extendTimepoints`). -/
private def prepareAntecedent (g : MVarId) (registry dt hAnd : Expr) (binders : Array FVarId) :
    MetaM Antecedent := do
  let (obs, observeds, times, others) ← antecedentLeaves g registry dt hAnd
  let (aliases, others) ← timeAliases (← times.mapM whnf) others
  let obs ← obs.mapM (transportAliases aliases)
  let others ← others.mapM (transportAliases aliases)
  let mut slots : Array Expr := #[]
  let mut obsSlots : Array Nat := #[]
  for t in times do
    let t := (← substAliases aliases t).1
    let mut k? : Option Nat := none
    for s in slots, k in [0:slots.size] do
      if k?.isNone && (← isDefEq t s) then k? := some k
    match k? with
    | some k => obsSlots := obsSlots.push k
    | none =>
        obsSlots := obsSlots.push slots.size
        slots := slots.push t
  let allSlots ← extendTimepoints binders slots others
  return { obs, observeds, obsSlots, others, slots := allSlots, aliases }

/-- The constraints the antecedent's other conjuncts seed after its observations, with their
realizations.  Each conjunct `P` is reflected into a formula `φ` exactly as the consequent is
(a message equality `s = t` becomes the atom `mEq`, equality modulo the theory) and seeded as
its negation normal form, with every time equality's smaller slot first, as `Constraint.eqIdx`
writes it (`canonTEqAll`); its proof of `P` realizes it through `evalT φ ↔ P`. -/
private def antecedentConstraints (sig tsig registry dt qv iv : Expr)
    (binds : Array (Nat × Expr)) (timeEnv : Array (Expr × Expr)) (nextTerm nextTime : Nat)
    (others : Array Expr) : MetaM (Array Expr × Array Expr) := do
  let theory ← mkAppM ``GRuleRegistry.theory #[registry]
  let mut cons : Array Expr := #[]
  let mut pfs : Array Expr := #[]
  for h in others do
    let P ← instantiateMVars (← inferType h)
    let φ ← reflectFormula sig tsig registry dt binds timeEnv nextTerm nextTime P
    let hIff ← proveFormulaEvalIff registry φ dt qv iv P
    let nnf ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.true, φ]
    let hNnf ← mkAppM ``Iff.mpr
      #[← mkAppM `Tamalean.Core.TraceFormula.toNNF_evalT
          #[theory, φ, mkConst ``Bool.true, dt, qv, iv],
        ← mkAppM ``Iff.mpr #[hIff, h]]
    let pf ← mkAppM ``Iff.mpr
      #[← mkAppM `Tamalean.Core.Refutation.Checker.canonTEqAll_evalT #[theory, dt, nnf, qv, iv],
        hNnf]
    cons := cons.push
      (← mkAppOptM ``Constraint.formula #[some sig, some (← mkAppM ``canonTEqAll #[nnf])])
    pfs := pfs.push pf
  return (cons, pfs)

/-- Introduce a property's universal prefix and then its antecedent, and nothing more.

The prefix binders are the property's message and timepoint quantifiers: binders whose domain
is a type (`GTerm`, `Nat`).  The first binder whose domain is a proposition is the antecedent;
it is introduced and the walk stops.  Whatever follows is the consequent and stays the goal,
even when it is itself a binder: a consequent `¬ ψ` (definitionally `ψ → False`) or a nested
`∀ #ii. A @ #ii → ψ` must reach the checker's reflection as a formula, not as further
hypotheses.  Each step looks through reducible definitions and beta redexes first, and through
`whnf` only when that does not expose a binder. -/
partial def introPrefixAndAntecedent (g : MVarId) (acc : Array FVarId := #[]) :
    MetaM (Array FVarId × FVarId × MVarId) := g.withContext do
  let tgt ← whnfR (← instantiateMVars (← g.getType))
  let tgt ← if tgt.isForall then pure tgt else whnf tgt
  match tgt with
  | .forallE _ dom _ _ =>
      let g ← g.change tgt
      let isAntecedent ← isProp dom
      let (x, g') ← g.intro1
      if isAntecedent then
        return (acc, x, g')
      else
        introPrefixAndAntecedent g' (acc.push x)
  | _ => throwError "check: no antecedent to introduce{indentExpr tgt}"

/-- Unfold the head of a statement until it is `ModuloTheory.Holds` (or nothing unfolds). -/
partial def exposeHolds (e : Expr) : MetaM Expr := do
  if e.isAppOf `Tamalean.Core.ModuloTheory.Holds || e.isAppOf `Tamalean.Core.TraceFormula.HoldsE then
    return e
  match ← unfoldDefinition? e with
  | some e' => exposeHolds e'
  | none => return e

/-! ## The traces a goal is entered over

A property goal is refuted either on every valid trace (`checkPlan_sound`) or on every trace the
model's redundancy criteria `R` keep (`checkPlanR_sound`, with the hypothesis
`hnonredundant : R.NonRedundant dt` in scope).

* A goal stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant`,
  `TraceFormula.HoldsNonRedundant`) admits both: over every trace through
  `holdsNonRedundant_of_holds`.
* A lemma over every trace (`ModuloTheory.Holds`) admits non-redundant traces through the bridge
  (`ModuloTheory.holds_iff_holdsNonRedundant`, proved for all criteria) when `bridge?` finds it
  applies: the option `tamalean.redundancyBridge` is on, the registry has a
  `HasRedundancyCriteria` instance, and the formula is bridgeable (`TraceFormula.bridgeableB`: no
  `KU` action, time-guarded, closed).  `bridge?` also produces the evidence the bridge takes, and
  the entry applies the bridge only through it.
* Any other goal, the checker's shallow reading among them, is refuted over every trace.

`refute_enter`, which has no plan, and `check_open_partial`, whose open leaves the user proves,
enter a goal over non-redundant traces when it admits them: `hnonredundant` is then in scope for
the step tactics and the user's leaf proofs, and their proofs go through `leavesClosedR_sound`.
`certify`, `check` and `check_open` prove a goal over every trace unless their plan uses a
reduction that needs non-redundant traces (`Plan.needsNonRedundant`) or, for `certify`, closes a
leaf by a forbidden pattern of the criteria (`Search.checksOverEveryTrace`); their proof terms
then do not go through non-redundant traces at all. -/

/-- **Opting out of the bridge**, for debugging and regression comparison only.  With
`set_option tamalean.redundancyBridge false`, a lemma stated over every trace is always refuted
over every trace; a goal stated over non-redundant traces is still entered over them. -/
register_option tamalean.redundancyBridge : Bool := {
  defValue := true
  descr := "the refutation tactics refute a lemma whose formula is bridgeable (no `KU` action, \
    time-guarded, closed) over the traces the model's redundancy criteria keep, when the bridge \
    applies to them; `false` refutes it over every trace (debugging and regression comparison \
    only)"
}

/-- The traces a goal's refutation is realized on. -/
inductive EntryMode where
  /-- Every valid trace: the refutation is checked with `checkPlan`. -/
  | allTraces
  /-- Every trace the model's redundancy criteria `R` keep: `hnonredundant : R.NonRedundant dt`
  is in scope, and the refutation may be checked with `checkPlanR`. -/
  | nonRedundant
  deriving BEq, Inhabited

/-- A property goal's statement, as the tactics read it. -/
inductive PropertyStatement where
  /-- `ModuloTheory.Holds registry φ`: over every trace, modulo the equations.  The registry is
  `none` for a `TraceFormula.HoldsE` whose equations are not a registry's. -/
  | holds (registry : Option Expr) (φ : Expr)
  /-- `TraceFormula.HoldsNonRedundant registry R φ` (`ModuloTheory.HoldsNonRedundant registry φ`
  is it for the instance's criteria): over the traces the criteria `R` keep. -/
  | holdsNonRedundant (registry R φ : Expr)
  /-- Anything else: the checker's shallow reading (`tamarinCheckerProperty`), say. -/
  | other

/-- Unfold the head of a statement until it is one of `PropertyStatement`'s (or nothing
unfolds). -/
partial def exposeStatement (e : Expr) : MetaM Expr := do
  if [`Tamalean.Core.ModuloTheory.Holds, `Tamalean.Core.TraceFormula.HoldsE,
      `Tamalean.Core.ModuloTheory.HoldsNonRedundant,
      `Tamalean.Core.TraceFormula.HoldsNonRedundant].any
      e.isAppOf then
    return e
  match ← unfoldDefinition? e with
  | some e' => exposeStatement e'
  | none => return e

/-- The registry whose equations `E` is (`ModuloTheory.equations registry`), if it is one. -/
private def registryOfEquations? (E : Expr) : Option Expr :=
  if E.isAppOfArity ``Tamalean.Core.ModuloTheory.equations 3 then some E.getAppArgs[1]! else none

/-- The criteria of a registry's `HasRedundancyCriteria` instance `inst`. -/
private def criteriaOf (registry inst : Expr) : MetaM Expr :=
  mkAppOptM `Tamalean.Core.HasRedundancyCriteria.criteria #[none, some registry, some inst]

/-- The data the checker over non-redundant traces reads from the criteria `R`
(`RedundancyCriteria.checkerData`), with their evidence, which instance search finds. -/
def criteriaData (R : Expr) : MetaM Expr :=
  -- the evidence is the last argument: `mkAppOptM` synthesizes it
  mkAppOptM `Tamalean.Core.RedundancyCriteria.checkerData #[none, none, some R, none]

/-- Read a goal's statement. -/
def readStatement (t : Expr) : MetaM PropertyStatement := do
  let t ← exposeStatement (← instantiateMVars t)
  let args := t.getAppArgs
  if t.isAppOfArity `Tamalean.Core.ModuloTheory.Holds 4 then
    return .holds (some args[1]!) args[3]!
  if t.isAppOfArity `Tamalean.Core.TraceFormula.HoldsE 4 then
    return .holds (registryOfEquations? args[2]!) args[3]!
  if t.isAppOfArity `Tamalean.Core.ModuloTheory.HoldsNonRedundant 5 then
    return .holdsNonRedundant args[1]! (← criteriaOf args[1]! args[3]!) args[4]!
  if t.isAppOfArity `Tamalean.Core.TraceFormula.HoldsNonRedundant 4 then
    return .holdsNonRedundant args[1]! args[2]! args[3]!
  return .other

/-- The formula evaluates to a bridgeable one (`TraceFormula.bridgeableB`), in the kernel. -/
def bridgeable (φ : Expr) : MetaM Bool := do
  return (← kernelWhnf (← mkAppM ``TraceFormula.bridgeableB #[φ])).isConstOf ``Bool.true

/-- The bridge from `ModuloTheory.Holds registry φ` to the traces the model's criteria keep, with
the evidence it takes. -/
structure BridgeEvidence where
  /-- The registry's `HasRedundancyCriteria` instance. -/
  inst : Expr
  /-- Its criteria. -/
  criteria : Expr
  /-- `hb : φ.bridgeableB = true`, by `rfl`, which the kernel checks. -/
  hb : Expr

/-- **The gate of the bridge**, for a lemma over every trace of `registry` with formula `φ`: the
bridge and its evidence, or `none` when it does not apply: the option `tamalean.redundancyBridge`
is off, the registry has no `HasRedundancyCriteria` instance, or `φ` is not bridgeable.  The bridge
is proved for all criteria, so the instance's criteria are not inspected.  The mode decision and
the entry both go through it. -/
def bridge? (registry φ : Expr) : MetaM (Option BridgeEvidence) := do
  unless tamalean.redundancyBridge.get (← getOptions) do return none
  let some inst ← synthInstance? (← mkAppM `Tamalean.Core.HasRedundancyCriteria #[registry])
    | return none
  unless ← bridgeable φ do return none
  let criteria ← criteriaOf registry inst
  let hbTy ← mkEq (← mkAppM ``TraceFormula.bridgeableB #[φ]) (mkConst ``Bool.true)
  let hb ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) hbTy
  return some { inst, criteria, hb }

/-- The redundancy criteria a goal with statement `st` is entered over non-redundant traces with,
if it admits them (see above). -/
def nonRedundantCriteria? (st : PropertyStatement) : MetaM (Option Expr) := do
  match st with
  | .holds (some registry) φ => return (← bridge? registry φ).map (·.criteria)
  | .holdsNonRedundant _ R _ => return some R
  | _ => return none

/-- The mode a goal is entered in by `refute_enter`, which has no plan, and by
`check_open_partial`, whose open leaves the user proves: over non-redundant traces when it admits
them. -/
def preferredMode (g : MVarId) : MetaM EntryMode := do
  let admits := (← nonRedundantCriteria? (← readStatement (← g.getType))).isSome
  return if admits then .nonRedundant else .allTraces

/-- The plan uses a reduction that needs non-redundant traces (`Plan.needsNonRedundant`),
evaluated in the kernel. -/
def planNeedsNonRedundant (plan : Expr) : MetaM Bool := do
  let needs ← mkAppM ``Plan.needsNonRedundant #[← instantiateMVars plan]
  return (← kernelWhnf needs).isConstOf ``Bool.true

/-- The mode a goal is proved in by the plan `plan`: over every trace, unless the plan uses a
reduction that needs non-redundant traces. -/
def planMode (tactic : String) (g : MVarId) (plan : Expr) : MetaM EntryMode := do
  unless ← planNeedsNonRedundant plan do
    return .allTraces
  if (← nonRedundantCriteria? (← readStatement (← g.getType))).isSome then return .nonRedundant
  throwError "{tactic}: the plan uses a reduction that is sound only on non-redundant traces, and \
    this goal neither is stated over them nor bridges to them"

/-- Close `g` by `h.mpr ?new`, for `h : A ↔ B` whose `A` is `g`'s statement; return `?new : B`. -/
private def replaceByMpr (g : MVarId) (h : Expr) : MetaM MVarId := do
  let ty ← whnfR (← inferType h)
  let some (a, b) := ty.app2? ``Iff | throwError "check: expected an equivalence{indentExpr ty}"
  unless ← isDefEq (← g.getType) a do
    throwError "check: the goal is not the statement{indentExpr a}"
  let g' ← mkFreshExprSyntheticOpaqueMVar b (← g.getTag)
  g.assign (← mkAppM ``Iff.mpr #[h, g'])
  return g'.mvarId!

/-- Close a goal `φ.HoldsNonRedundant registry R` by `holdsNonRedundant_of_holds ?new`; return
`?new : φ.Holds registry`, the goal over every trace. -/
private def holdsOfHoldsNonRedundant (g : MVarId) (registry R φ : Expr) : MetaM MVarId := do
  let g' ← mkFreshExprSyntheticOpaqueMVar (← mkAppM `Tamalean.Core.TraceFormula.Holds #[registry, φ])
    (← g.getTag)
  g.assign (← mkAppOptM `Tamalean.Core.TraceFormula.holdsNonRedundant_of_holds
    #[none, some registry, some R, some φ, some g'])
  return g'.mvarId!

/-- Move a goal stated over non-redundant traces, or bridgeable to them, to the checker's
statement over them, `φ.HoldsNonRedundant registry R`.  A lemma over every trace crosses the bridge
only through its gate (`bridge?`), whatever mode the caller asked for. -/
private def nonRedundantTarget (g : MVarId) : PropertyStatement → MetaM MVarId
  | .holds (some registry) φ => do
      -- the bridge: `ModuloTheory.Holds registry φ ↔ φ.HoldsNonRedundant registry R`, with the
      -- evidence its gate produced
      let some b ← bridge? registry φ
        | throwError "check: the bridge to non-redundant traces does not apply to this goal (the \
            option `tamalean.redundancyBridge` is off, the registry has no \
            `HasRedundancyCriteria` instance, or the formula is not bridgeable)"
      replaceByMpr g
        (← mkAppOptM `Tamalean.Core.ModuloTheory.holds_iff_holdsNonRedundant
          #[none, some registry, none, some b.inst, some φ, some b.hb])
  | .holdsNonRedundant registry R φ => do
      g.replaceTargetDefEq (← mkAppM `Tamalean.Core.TraceFormula.HoldsNonRedundant #[registry, R, φ])
  | _ => throwError "check: this goal is not stated over non-redundant traces, and does not \
      bridge to them"

/-- Close a goal `φ.HoldsNonRedundant registry R` by `HoldsNonRedundant.intro ?new`; return
`?new : ∀ dt, DetailedTraces dt → FreshUnique dt → R.NonRedundant dt → …`, the valid trace's two
hypotheses apart. -/
private def introValidTrace (g : MVarId) : MetaM MVarId := do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity `Tamalean.Core.TraceFormula.HoldsNonRedundant 4 do
    throwError "check: expected a statement over non-redundant traces{indentExpr t}"
  let args := t.getAppArgs
  let intro ← mkAppOptM `Tamalean.Core.TraceFormula.HoldsNonRedundant.intro
    #[some args[0]!, some args[1]!, some args[2]!, some args[3]!]
  let .forallE _ dom _ _ ← whnf (← inferType intro)
    | throwError "check: unexpected shape of `HoldsNonRedundant.intro`"
  let g' ← mkFreshExprSyntheticOpaqueMVar dom (← g.getTag)
  g.assign (mkApp intro g')
  return g'.mvarId!

/-- The proof of `registry.ValidTrace dt` from the trace hypotheses `htr` and `hfu`. -/
def mkValidTrace (registry dt : Expr) (htr hfu : FVarId) : MetaM Expr := do
  mkExpectedTypeHint (← mkAppM ``And.intro #[.fvar htr, .fvar hfu])
    (← mkAppM `Tamalean.Core.GRuleRegistry.ValidTrace #[registry, dt])

/-- Unfold the interpreter in the goal `φ.evalT registry.theory dt …`, down to the property's
own propositions. -/
private def unfoldInterpreter (g : MVarId) : TacticM MVarId := do
  try
    let (gs, _) ← Lean.Elab.runTactic g (← `(tactic|
      simp only [$(mkCIdent `Tamalean.Core.TraceFormula.evalT):term,
        GActionPattern.evalT, GActionPattern.eval,
        GTermPattern.evalT, GTermPattern.eval_metaVar, GTermPattern.eval_concrete,
        GTermPattern.eval_func, List.map_cons, List.map_nil, VarSort.ok,
        TimeValuation.set, TermValuation.set, TraceFormula.dummyTV, TraceFormula.dummyIV,
        $(mkCIdent `Tamalean.Core.GTheory.TermEq):term,
        $(mkCIdent `Tamalean.Core.GRuleRegistry.actionAtIdx_eq):term,
        true_and, and_true, true_implies]))
    match gs with
    | [g'] => pure g'
    | _ => pure g
  catch _ => pure g

/-- Enter the checker's statement `φ.Holds registry` (or, `nonRedundant`,
`φ.HoldsNonRedundant registry R`): introduce the trace binders `dt`, `htr`, `hfu` (and
`hnonredundant`), unfold the interpreter, and enter the formula's universal prefix and its
antecedent. -/
private def enterCheckerStatement (g : MVarId) (nonRedundant : Bool) :
    TacticM (Array FVarId × FVarId × MVarId) := do
  let g ← if nonRedundant then introValidTrace g
    else try g.deltaTarget (· == `Tamalean.Core.TraceFormula.Holds) catch _ => pure g
  -- exactly the trace binders: `dt`, `htr`, `hfu`
  let (fvars1, g1) ← g.introN 3
  -- and, over non-redundant traces, `hnonredundant : R.NonRedundant dt`
  let (fvars1, g1) ← if nonRedundant then do
      let (hn, g1) ← g1.intro `hnonredundant
      pure (fvars1.push hn, g1)
    else pure (fvars1, g1)
  let g2 ← unfoldInterpreter g1
  let (fvars2, hAnd, g3) ← introPrefixAndAntecedent g2
  return (fvars1 ++ fvars2, hAnd, g3)

/-- Enter a goal over all traces, in the modulo-`E` or the shallow shape (`enterPropertyGoal`). -/
private def enterOverAllTraces (g : MVarId) :
    Lean.Elab.Tactic.TacticM (Array FVarId × FVarId × MVarId) := do
  let tgt ← whnfR (← g.getType)
  match tgt.getAppFnArgs with
  | (`Tamalean.Core.ModuloTheory.Holds, _) | (`Tamalean.Core.TraceFormula.HoldsE, _) =>
      -- modulo-E shape: spend faithfulness, then unfold the interpreter
      -- `ModuloTheory.Holds` is an abbreviation for `HoldsE`, so the goal may present as
      -- either; spend faithfulness in both cases.
      -- A goal stated by name (the `abbrev` a `.spthy` lemma becomes) is first unfolded to
      -- the `ModuloTheory.Holds` it names, so that the bridge's rewrite finds it.
      let g ← do
        let t ← instantiateMVars (← g.getType)
        if t.isAppOf `Tamalean.Core.ModuloTheory.Holds ||
            t.isAppOf `Tamalean.Core.TraceFormula.HoldsE then
          pure g
        else g.replaceTargetDefEq (← exposeHolds t)
      let g ← do
        let (gs, _) ← Lean.Elab.runTactic g
          (← `(tactic| rw [$(mkCIdent `Tamalean.Core.ModuloTheory.holds_iff):term]))
        match gs with
        | [g'] => pure g'
        | _ => throwError "check: the modulo-E bridge did not leave a single goal"
      enterCheckerStatement g (nonRedundant := false)
  | _ =>
      -- shallow shape, as `tamarinCheckerProperty` produces it: the outer binders stop at
      -- the (unreduced) `forallTraces` application
      let (fvars1, g1) ← g.intros
      let g1u ← try g1.deltaTarget (· == `Tamalean.Core.GRuleRegistry.forallTraces)
        catch _ => pure g1
      let (fvars2, g2) ← g1u.introN 3
      let (fvars3, hAnd, g3) ← introPrefixAndAntecedent g2
      -- this reading states the message binders bare, where the refutation binds their normal
      -- forms; only an antecedent of actions pins them, through the plan's observation patterns
      g3.withContext do
        for h in ← splitAntecedent g3 (.fvar hAnd) do
          let ty ← whnfR (← inferType h)
          unless ty.isAppOf `Tamalean.Core.GRuleRegistry.actionAtIdx
              || ty.isAppOf `Tamalean.Core.GDetailedTrace.actionAtIdx do
            throwError "check: in the checker's reading (`tamarinCheckerProperty`) the \
              antecedent may only observe actions, but it has the conjunct{indentExpr ty}\n\
              state the property with `tamarinProperty` to use equalities, orderings or \
              negations there"
      return (fvars1 ++ fvars2 ++ fvars3, hAnd, g3)

/-- Enter a property goal, in any of its shapes.

* the **shallow** shape `∀ x⃗ i⃗, registry.forallTraces fun dt => hyp → conseq`, as
  `tamarinCheckerProperty` produces it: intro the binders, unfold `forallTraces`, intro
  `dt`/`htr`/`hfu` and the antecedent;
* the **modulo-`E`** shape `ModuloTheory.Holds registry φ` (`tamarinProperty`): rewrite
  with `ModuloTheory.holds_iff` — this is where the registry's faithfulness to `E` is
  spent — then unfold the interpreter and enter the formula's universal prefix and its
  antecedent.  A statement over non-redundant traces (`ModuloTheory.HoldsNonRedundant`,
  `TraceFormula.HoldsNonRedundant`) is entered through `holdsNonRedundant_of_holds`.

With `mode := .nonRedundant` the goal is entered over non-redundant traces instead (see above),
and the trace binders are followed by `hnonredundant : R.NonRedundant dt`.

In every shape exactly the universal prefix and the antecedent are introduced
(`introPrefixAndAntecedent`): the consequent stays the goal, whatever its shape.

Returns the introduced free variables (so the caller can find `DetailedTraces`/`FreshUnique`,
and `NonRedundant`, by type), the antecedent hypothesis, and the resulting goal. -/
def enterPropertyGoal (g : MVarId) (mode : EntryMode := .allTraces) :
    Lean.Elab.Tactic.TacticM (Array FVarId × FVarId × MVarId) := do
  let st ← readStatement (← g.getType)
  match mode, st with
  | .nonRedundant, _ => enterCheckerStatement (← nonRedundantTarget g st) (nonRedundant := true)
  | .allTraces, .holdsNonRedundant registry R φ =>
      let g ← nonRedundantTarget g st
      enterCheckerStatement (← holdsOfHoldsNonRedundant g registry R φ) (nonRedundant := false)
  | .allTraces, _ => enterOverAllTraces g

/-- The hypothesis `hn : R.NonRedundant dt` among `fvars`, with its criteria `R`: the hypotheses
of a goal entered over non-redundant traces. -/
def nonRedundantHyp? (fvars : Array FVarId) : MetaM (Option (Expr × FVarId)) := do
  for f in fvars do
    let ty ← instantiateMVars (← f.getType)
    if ty.isAppOfArity `Tamalean.Core.RedundancyCriteria.NonRedundant 4 then
      return some (ty.getAppArgs[2]!, f)
  return none

/-- An instance of the certificate class `cls` for `e`, or for `e` with its head unfolded: a
certificate instance names the data it certifies (a model's list of sources, a lemma's
constructor), while the tactics may hold the data under another name (`DefaultSources.sources`
names its instance's list, a constant names its value).  Each round unfolds the head of `e` once
(a class projection of an instance, else a definition), at most `fuel` times. -/
partial def findCertificate (cls : Name) (e : Expr) (fuel : Nat := 8) : MetaM (Option Expr) := do
  let inst? ← synthInstance? (← mkAppM cls #[e])
  if inst?.isSome || fuel == 0 then return inst?
  let proj? ← unfoldProjInst? e
  let next? ← if proj?.isSome then pure (proj?.map (·.headBeta)) else unfoldDefinition? e
  next?.elim (pure none) fun e' => findCertificate cls e' (fuel - 1)

/-- **The certificate of the source refinements `refs`**, a proof of `∀ r ∈ refs, r.Sound`: the
hypothesis the checker's soundness theorems take.  It is found as an instance of
`CertifiedSources` (`findCertificate`); a list without one is an error, which says how to
register it. -/
def sourcesCertificate (refsExpr : Expr) : MetaM Expr := do
  let inst ← (← findCertificate `Tamalean.Core.CertifiedSources refsExpr).getDM <| throwError
    "no certificate for the source refinements{indentExpr refsExpr}\n\
      A proof needs one: register `instance : CertifiedSources <list> := ⟨<its soundness>⟩` \
      for the list (or for the list a `DefaultSources` instance names)."
  mkAppOptM `Tamalean.Core.CertifiedSources.sound #[none, none, some refsExpr, some inst]

/-- Internal elaborator shared by the default and refinement-aware `check`
surface syntaxes below. -/
elab "check_with_sources " refsStx:term " in " planStx:term : tactic => do
  let planExpr ← Lean.Elab.Tactic.elabTerm planStx none
  -- Intro the universal vars, unfold `forallTraces`, intro `htr`/`hfu`/antecedent: over all
  -- traces, unless the plan uses a reduction that needs non-redundant traces.
  let g ← getMainGoal
  let mode ← planMode "check" g planExpr
  let (fvars, hAnd, g2) ← enterPropertyGoal g mode
  let fvars1 := fvars
  g2.withContext do
    let mut htr? : Option FVarId := none
    let mut hfu? : Option FVarId := none
    for f in fvars do
      match (← whnfR (← f.getType)).getAppFnArgs with
      | (`Tamalean.Core.GRuleRegistry.DetailedTraces, _) => htr? := some f
      | (`Tamalean.Core.GDetailedTrace.FreshUnique, _) => hfu? := some f
      | _ => pure ()
    let some htr := htr? | throwError "check: no `DetailedTraces` hypothesis in scope"
    let some hfu := hfu? | throwError "check: no `FreshUnique` hypothesis in scope"
    let htrArgs := (← htr.getType).getAppArgs
    let sig := htrArgs[0]!
    let registry := htrArgs[1]!
    let dt := htrArgs[2]!
    let nonRedundant? ← if mode == .nonRedundant then nonRedundantHyp? fvars else pure none
    if mode == .nonRedundant && nonRedundant?.isNone then
      throwError "check: no `NonRedundant` hypothesis in scope"
    let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
    let tsig ← mkAppM ``GActionSignature.toGTermSignature #[actionSig]
    -- Split the observations from the actual antecedent.  Some observation-
    -- consuming plan nodes can refer to actions introduced by earlier reductions,
    -- so their number is not in general the number of antecedent conjuncts.
    let obsPats ← collectObsPatterns planExpr
    -- The antecedent: its observations, its other conjuncts, and one slot per timepoint,
    -- its timepoint equalities solved by substitution (`prepareAntecedent`).
    let ante ← prepareAntecedent g2 registry dt (Expr.fvar hAnd) fvars
    let (obs, observeds, others) := (ante.obs, ante.observeds, ante.others)
    -- Recover `qv` by matching each observation pattern against its conjunct.
    --
    -- A later reduction may consume an observation introduced by the plan itself
    -- (for example `openExistsAction K(s)` followed by `consumes K(s) KU(s)`).
    -- Such a pattern need not match the antecedent action.  If direct recovery
    -- fails, use the shallow property's universally quantified message variables
    -- in their source order, and reflect the actual antecedent actions under that
    -- valuation.  Existing directly-matched plans keep their explicit meta layout.
    -- An antecedent with equalities always takes the source order: a variable an
    -- equality alone fixes occurs in no observation.
    let mut binds : Array (Nat × Expr) := #[]
    let mut directMatch := obsPats.size == obs.size && others.isEmpty
    if directMatch then
      for pat in obsPats, observed in observeds do
        let matched? ←
          (try pure (some (← collectActionBinds pat observed)) catch _ => pure none)
        match matched? with
        | some newBinds => binds := binds ++ newBinds
        | none => directMatch := false
    let mut seedPats := obsPats
    if !directMatch then
      binds := #[]
      let termTy ← mkAppM ``GTerm #[tsig]
      let mut nextId := 0
      for f in fvars1 do
        if ← isDefEq (← whnfR (← f.getType)) termTy then
          -- The property's outer message binders are `allM`s of the reflected
          -- formula, so — exactly as for an inner quantifier (`boundMsgValue`) —
          -- the goal never mentions `f` bare: every occurrence is
          -- `registry.theory.normTerm f`, the value `evalT`'s `tv.set` records.
          -- Binding the bare `f` makes `reflectTermPat` miss every occurrence and
          -- fall back to `.concrete`, which no plan pattern can match.
          binds := binds.push (nextId, ← boundMsgValue registry (.fvar f))
          nextId := nextId + 1
      seedPats := #[]
      for observed in observeds do
        seedPats := seedPats.push (← reflectActionPat sig tsig binds observed)
    let qv ← buildReplayQv tsig binds
    let timepoints := ante.slots
    let iv ← mkIv timepoints
    -- For each observation, prove `pat.eval qv = observed`, then rewrite the
    -- registry-aware hypothesis.  Its normalized query is definitionally the
    -- `pat.evalT registry.theory qv` used by the `observed` constraint.
    let mut obsRw : Array Expr := #[]
    let mut obsCons : Array Expr := #[]
    for pat in seedPats, h in obs, k in [0:seedPats.size] do
      let aEval ← mkAppM ``GActionPattern.eval #[pat, qv]
      let hAeq ← proveEvalEq aEval observeds[k]!
      obsRw := obsRw.push (← rewriteWith g2 h (← mkAppM ``Eq.symm #[hAeq]))
      let slot ← mkAppM ``TimeMetaId.mk #[mkNatLit ante.obsSlots[k]!]
      obsCons := obsCons.push (← mkAppOptM ``Constraint.observed #[some sig, some pat, some slot])
    -- Reflect the whole consequent, its solved timepoints replaced, then seed its negation in
    -- NNF as one formula.  Any conjunction/disjunction decomposition is therefore explicit in
    -- the plan.
    let (goalTy, hGoal?) ← substAliases ante.aliases (← whnfR (← g2.getType))
    let mut timeEnv : Array (Expr × Expr) := #[]
    for tp in timepoints, k in [0:timepoints.size] do
      timeEnv := timeEnv.push (tp, ← mkAppM ``TimeMetaId.mk #[mkNatLit k])
    let nextTerm := binds.foldl (fun n binding => max n (binding.1 + 1)) 0
    let theory ← mkAppM ``GRuleRegistry.theory #[registry]
    let formula ← reflectFormula sig tsig registry dt binds timeEnv nextTerm timepoints.size goalTy
    let negFormula ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.false, formula]
    let tail ← mkAppOptM ``Constraint.formula #[some sig, some negFormula]
    let (eqCons, eqPfs) ← antecedentConstraints sig tsig registry dt qv iv binds timeEnv nextTerm
      timepoints.size others
    let seed ← mkSeedCtx sig (obsCons ++ eqCons) tail
    let hEvalIff ← proveFormulaEvalIff registry formula dt qv iv goalTy
    -- `by_contra`: introduce `hne : ¬ goal`, build `False`, abstract, and assign
    -- `Classical.byContradiction`.
    let negGoal ← mkAppM ``Not #[← g2.getType]
    withLocalDeclD `hne negGoal fun hne => do
      -- `hne` and the theory-aware reflection bridge realise the negated formula.
      let notEval ← withLocalDeclD `heval (← mkAppM `Tamalean.Core.TraceFormula.evalT
          #[theory, dt, formula, qv, iv]) fun heval => do
        let shallowPf ← mkAppM ``Iff.mp #[hEvalIff, heval]
        let goalPf ← match hGoal? with
          | some hGoal => mkEqMPR hGoal shallowPf
          | none => pure shallowPf
        mkLambdaFVars #[heval] (.app hne goalPf)
      let hnorm ← mkAppM `Tamalean.Core.TraceFormula.toNNF_evalT
        #[theory, formula, mkConst ``Bool.false, dt, qv, iv]
      let tailPf ← mkAppM ``Iff.mpr #[hnorm, notEval]
      let cons := (obsCons ++ eqCons).push tail
      let pfs := (obsRw ++ eqPfs).push tailPf
      let realFn ← mkRealFn registry dt qv iv seed cons pfs
      -- `⟨qv, iv, realFn⟩ : CtxRealized registry dt seed`.  Both existential motives
      -- are supplied *explicitly* (`mkAppOptM`); inferring them from the witness is
      -- ambiguous (higher-order), so `mkAppM`/`mkExpectedTypeHint` cannot solve them.
      let cTy ← mkAppM ``Constraint #[sig]
      -- `mkAllHolds tv' iv' := ∀ c ∈ seed, c.holds registry dt tv' iv'`
      let mkAllHolds ← withLocalDeclD `tv' (← inferType qv) fun tv' =>
        withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' => do
          let body ← withLocalDeclD `c cTy fun cVar => do
            mkForallFVars #[cVar]
              (← mkArrow (← mkAppM ``Membership.mem #[seed, cVar])
                (← mkAppM `Tamalean.Core.Refutation.Checker.Constraint.holds
                  #[registry, dt, tv', iv', cVar]))
          mkLambdaFVars #[tv', iv'] body
      -- inner: `∃ iv, innerPred qv iv`, motive `fun iv => mkAllHolds qv iv`
      let innerPred ← withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' => do
        mkLambdaFVars #[iv'] (mkAllHolds.beta #[qv, iv'])
      let inner ← mkAppOptM ``Exists.intro
        #[some (mkConst ``TimeValuation), some innerPred, some iv, some realFn]
      -- outer: `∃ tv, ∃ iv, mkAllHolds tv iv`, motive `fun tv => ∃ iv, mkAllHolds tv iv`
      let outerPred ← withLocalDeclD `tv' (← inferType qv) fun tv' => do
        let innerExTy ← mkAppM ``Exists #[← (do
          withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' =>
            mkLambdaFVars #[iv'] (mkAllHolds.beta #[tv', iv']))]
        mkLambdaFVars #[tv'] innerExTy
      let real ← mkAppOptM ``Exists.intro
        #[some (← inferType qv), some outerPred, some qv, some inner]
      let refTy ← mkAppM ``SourceRefinement #[registry]
      let refsExpr ← Lean.Elab.Tactic.elabTerm refsStx (some (← mkAppM ``List #[refTy]))
      -- Re-check the supplied plan against this exact normalized seed in the kernel.
      let chk ← match nonRedundant? with
        | none => mkAppM ``checkPlan #[registry, refsExpr, seed, planExpr]
        | some (R, _) => do
            mkAppM ``checkPlanR #[registry, refsExpr, ← criteriaData R, seed, planExpr]
      let hchk ← withOptions (·.set ``maxRecDepth (8000 : Nat)) do
        -- `mkDecideProof` only *builds* `of_decide_eq_true (id (Eq.refl true))`; it runs no
        -- reduction of its own, so a plan that does **not** check slipped through here and
        -- surfaced as an opaque `(kernel) application type mismatch` when the declaration was
        -- added.  Evaluate the check first — through the kernel, which is the same computation
        -- the `decide` proof will replay — and report the failure where it happened.
        let v ← kernelWhnf chk
        if v.isConstOf ``Bool.true then
          mkDecideProof (← mkEq chk (mkConst ``Bool.true))
        else if v.isConstOf ``Bool.false then
          throwError "check: this plan does not check against the seeded context{indentExpr seed}\n\
            (`check_open_partial` exposes the leaves the plan leaves open)"
        else
          throwError "check: plan evaluation got stuck at{indentExpr v}"
      let hrefs ← sourcesCertificate refsExpr
      let falsePf ← match nonRedundant? with
        | none =>
            mkAppM `Tamalean.Core.Refutation.Checker.checkPlan_sound
              #[registry, refsExpr, hrefs, .fvar htr, .fvar hfu, planExpr, seed, hchk, real]
        | some (R, hn) =>
            mkAppM `Tamalean.Core.Refutation.Checker.checkPlanR_sound #[registry, refsExpr, hrefs, R,
              ← mkValidTrace registry dt htr hfu, .fvar hn, planExpr, seed, hchk, real]
      let proof ← mkLambdaFVars #[hne] falsePf
      g2.assign (← mkAppM ``Classical.byContradiction #[proof])

/-- `check plan [using refs]` — prove a `tamarinProperty` goal by the plan `plan`, which the
kernel checks.  Without `using`, with the registry's registered `DefaultSources` (the raw
auto-computed sources if the protocol registered none); with it, with the certified
source refinements `refs`, retaining the raw fallback for unmatched producer queries.  Either
list needs its certificate (`CertifiedSources`). -/
syntax (name := checkStx) "check " term (" using " term)? : tactic

macro_rules
  | `(tactic| check $plan) =>
      `(tactic| check_with_sources Tamalean.Core.DefaultSources.sources in $plan)
  | `(tactic| check $plan using $refs) => `(tactic| check_with_sources $refs in $plan)

/-!
## Hybrid mode (`check_open`): decidable spine, Lean-context leaves

The reduction spine is checked exactly as in `check` (kernel evaluation of
`checkPlanLeaves`), but leaves the plan checker's closer (`checkCloserT`) cannot discharge become
ordinary Lean goals: the leaf's constraints are realized as hypotheses and a
fixed tactic cocktail (`omega`/`grind`/`simp_all`) derives the contradiction.
-/

/-- Peel a `List` literal spine, whnf-ing each cons cell. -/
partial def peelList (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Array Expr) := do
  let e ← kernelWhnf e
  match_expr e with
  | List.nil _ => return acc
  | List.cons _ hd tl => peelList tl (acc.push hd)
  | _ => throwError "list evaluation stuck at{indentExpr e}"

/-- Normalize a constructor tree through the kernel: whnf the head, then
recurse into the constructor's *fields* (parameters — e.g. the signature —
and proof fields stay untouched). -/
private partial def kernelNormalize (e : Expr) : MetaM Expr := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let .const n _ := fn | return e
  let some (.ctorInfo ci) := (← getEnv).find? n | return e
  let args := e.getAppArgs
  let mut newArgs := args
  for i in [ci.numParams : args.size] do
    unless ← isProof args[i]! do
      newArgs := newArgs.set! i (← kernelNormalize args[i]!)
  return mkAppN fn newArgs

/-- Reduce one leaf constraint to the constructor form the cocktail's
`simp only` unfolding needs.  `ruleAt`'s embedded rule is exempt: it is an
opaque atom to the leaf automation, and normalizing it would inflate every
occurrence into a full rule literal. -/
private def literalConstraint (c : Expr) : MetaM Expr := do
  let c ← kernelWhnf c
  match_expr c with
  | Constraint.ruleAt sig lr slot =>
      return mkAppN c.getAppFn #[sig, lr, ← kernelNormalize slot]
  | _ => kernelNormalize c

/-- Rebuild a context as a literal list of reduced constraints. -/
def literalCtx (sig ctx : Expr) : MetaM Expr := do
  let cons ← peelList ctx
  let cons ← cons.mapM literalConstraint
  let cTy ← mkAppM ``Constraint #[sig]
  mkListLit cTy cons.toList

/-- Leaf realization prelude: introduce the leaf's valuations and unfold the
realized constraints into first-order hypotheses over `actionAtIdx` atoms,
`Nat` orderings, and term equalities.  The names `tv`/`iv`/`henv` are exposed
unhygienically so a user finishing a leaf by hand can reference them. -/
def leafPreludeStx : Lean.Elab.Tactic.TacticM Unit := do
  let tv := mkIdent `tv
  let iv := mkIdent `iv
  let henv := mkIdent `henv
  Lean.Elab.Tactic.evalTactic (← `(tactic| (
    rintro ⟨$tv:ident, $iv:ident, $henv:ident⟩
    simp [List.forall_mem_cons,
      $(mkCIdent `Tamalean.Core.Refutation.Checker.Constraint.holds):term, Constraint.observed,
      Constraint.eqIdx, Constraint.neIdx,
      Constraint.ltIdx, Constraint.eqTerm, Constraint.noAction,
      $(mkCIdent `Tamalean.Core.NNFFormula.evalT):term,
      $(mkCIdent `Tamalean.Core.NNFFormula.eval):term,
      $(mkCIdent `Tamalean.Core.FormulaAtom.evalT):term,
      $(mkCIdent `Tamalean.Core.FormulaAtom.eval):term,
      FormulaAtom.renameSlot,
      GFactPattern.evalT, GFactPattern.eval, GActionPattern.evalT,
      GActionPattern.eval, GTermPattern.eval,
      $(mkCIdent `Tamalean.Core.GTermCondition.evalT):term, GTermCondition.eval,
      VarSort.ok,
      TimeValuation.set, TermValuation.set,
      -- `TermEq` is *definitionally* `normTerm a = normTerm b`.  Left folded it is an
      -- opaque predicate, so the `stepActionEq` agent equations cannot transport the
      -- surfaced observations; unfolded, they are ordinary equations between the very
      -- `normTerm` terms the rest of the leaf is phrased in.
      $(mkCIdent `Tamalean.Core.GTheory.TermEq):term,
      -- The modulo-`E` statement normalizes a quantified message variable on the way in,
      -- and `evalT` normalizes it again, so a negated universal arrives quantified over
      -- `normTerm (normTerm t)` while the surfaced observations carry a single `normTerm`.
      -- Instantiating one from the other is then a semantic step no leaf tactic will take.
      -- Idempotence collapses the two and the shapes line up again.
      GTheory.normTerm_idempotent,
      List.getD] at $henv:ident
    -- `enterPropertyGoal` *folds* the property's own action atoms into
    -- `registry.actionAtIdx dt a i`, while leaf realization produces the raw
    -- `dt.actionAtIdx (normAction a) i`.  The two are definitionally equal --
    -- `GRuleRegistry.actionAtIdx_eq` is `rfl` -- so the kernel never sees a
    -- difference, but `grind` compares syntactically and does not unfold a
    -- semireducible `def`.  Unroll the folded form so both halves of the leaf
    -- agree; without this, a leaf whose contradiction needs the antecedent
    -- cannot see it.
    --
    -- The antecedent also still carries the slot renaming as `if {val := i} = {val := j}`
    -- chains: `henv` goes through a full `simp`, whose literal simprocs decide them, but
    -- the antecedent is only ever touched by `simp only`, which runs no simprocs it is not
    -- given.  `TermMetaId.mk.injEq` + `Nat.reduceEqDiff` + `reduceIte` decide them.
    try simp only [← $(mkCIdent `Tamalean.Core.GRuleRegistry.actionAtIdx_eq):term,
      GTheory.normAction_eq, GAction.mapTerms, List.map_cons, List.map_nil,
      TermMetaId.mk.injEq, Nat.reduceEqDiff, reduceIte,
      GTheory.normTerm_idempotent] at *)))

/-- The fixed leaf-discharge closer, run after the prelude. -/
def leafCloserStx : Lean.Elab.Tactic.TacticM Unit := do
  Lean.Elab.Tactic.evalTactic (← `(tactic| first
      | omega
      | grind
      | simp_all))

/-- Hybrid elaborator core: identical to `check_with_sources` up to seed
realization, then applies `leavesClosed_sound` and realizes each open leaf as
a Lean goal.  With `partialLeaves := false` the fixed cocktail must close
every leaf; with `true` the realized leaves are left as ordinary goals for
the user's own tactics.

`deReflect := false` short-circuits leaf handling entirely: the raw reflected
leaf obligations `CtxRealized registry dt leafᵢ → False` are left as goals, which
is what the interactive per-step tactics (`refute_enter`) build on.  `planStx? =
none` seeds the trivial plan `.close .contra`, so with `deReflect := false` the
single exposed goal is `CtxRealized registry dt seed → False` (or none, if the
seed is already contradictory).

The goal is entered over the traces `mode?` names, or else as the tactics decide (see "The
traces a goal is entered over"): over non-redundant traces when it admits them and there is no
plan, or the user proves the plan's leaves (`partialLeaves`), who may use `hnonredundant` there;
over every trace for a plan that uses no reduction needing non-redundant traces.  `check_open`'s
leaf cocktail does not see `hnonredundant`. -/
def checkOpenCore (partialLeaves : Bool) (deReflect : Bool)
    (refsStx : Syntax) (planStx? : Option Syntax) (mode? : Option EntryMode := none) :
    Lean.Elab.Tactic.TacticM Unit := do
  let g ← getMainGoal
  -- A supplied plan is elaborated first: which traces the goal is entered over depends on it.
  let plan? ← planStx?.mapM (Lean.Elab.Tactic.elabTerm · none)
  let mode ← match mode?, plan? with
    | some mode, _ => pure mode
    | none, none => preferredMode g
    | none, some plan => do
        if partialLeaves && (← preferredMode g) == .nonRedundant then pure .nonRedundant
        else planMode "check_open" g plan
  let (fvars, hAnd, g2) ← enterPropertyGoal g mode
  let (leafGoals, hnonredundant?) ← g2.withContext do
    let mut htr? : Option FVarId := none
    let mut hfu? : Option FVarId := none
    for f in fvars do
      match (← whnfR (← f.getType)).getAppFnArgs with
      | (`Tamalean.Core.GRuleRegistry.DetailedTraces, _) => htr? := some f
      | (`Tamalean.Core.GDetailedTrace.FreshUnique, _) => hfu? := some f
      | _ => pure ()
    let some htr := htr? | throwError "check_open: no `DetailedTraces` hypothesis in scope"
    let some hfu := hfu? | throwError "check_open: no `FreshUnique` hypothesis in scope"
    let htrArgs := (← htr.getType).getAppArgs
    let sig := htrArgs[0]!
    let registry := htrArgs[1]!
    let dt := htrArgs[2]!
    let nonRedundant? ← if mode == .nonRedundant then nonRedundantHyp? fvars else pure none
    if mode == .nonRedundant && nonRedundant?.isNone then
      throwError "check_open: no `NonRedundant` hypothesis in scope"
    let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
    let tsig ← mkAppM ``GActionSignature.toGTermSignature #[actionSig]
    -- Resolve the plan now that `sig` is known: an explicit plan term, or the
    -- trivial `.close .contra` used by `refute_enter` to expose the raw seed.
    let planExpr ← match plan? with
      | some plan => pure plan
      | none =>
          mkAppOptM ``Refutation.Plan.close
            #[some sig, some (mkConst ``Refutation.Closer.contra)]
    let obsPats ← collectObsPatterns planExpr
    let ante ← prepareAntecedent g2 registry dt (Expr.fvar hAnd) fvars
    let (obs, observeds, others) := (ante.obs, ante.observeds, ante.others)
    let mut binds : Array (Nat × Expr) := #[]
    let mut directMatch := obsPats.size == obs.size && others.isEmpty
    if directMatch then
      for pat in obsPats, observed in observeds do
        let matched? ←
          (try pure (some (← collectActionBinds pat observed)) catch _ => pure none)
        match matched? with
        | some newBinds => binds := binds ++ newBinds
        | none => directMatch := false
    let mut seedPats := obsPats
    if !directMatch then
      binds := #[]
      let termTy ← mkAppM ``GTerm #[tsig]
      let mut nextId := 0
      for f in fvars do
        if ← isDefEq (← whnfR (← f.getType)) termTy then
          -- The property's outer message binders are `allM`s of the reflected
          -- formula, so — exactly as for an inner quantifier (`boundMsgValue`) —
          -- the goal never mentions `f` bare: every occurrence is
          -- `registry.theory.normTerm f`, the value `evalT`'s `tv.set` records.
          -- Binding the bare `f` makes `reflectTermPat` miss every occurrence and
          -- fall back to `.concrete`, which no plan pattern can match.
          binds := binds.push (nextId, ← boundMsgValue registry (.fvar f))
          nextId := nextId + 1
      seedPats := #[]
      for observed in observeds do
        seedPats := seedPats.push (← reflectActionPat sig tsig binds observed)
    let qv ← buildReplayQv tsig binds
    let timepoints := ante.slots
    let iv ← mkIv timepoints
    let mut obsRw : Array Expr := #[]
    let mut obsCons : Array Expr := #[]
    for pat in seedPats, h in obs, k in [0:seedPats.size] do
      let aEval ← mkAppM ``GActionPattern.eval #[pat, qv]
      let hAeq ← proveEvalEq aEval observeds[k]!
      obsRw := obsRw.push (← rewriteWith g2 h (← mkAppM ``Eq.symm #[hAeq]))
      let slot ← mkAppM ``TimeMetaId.mk #[mkNatLit ante.obsSlots[k]!]
      obsCons := obsCons.push (← mkAppOptM ``Constraint.observed #[some sig, some pat, some slot])
    -- the consequent, its solved timepoints replaced
    let (goalTy, hGoal?) ← substAliases ante.aliases (← whnfR (← g2.getType))
    let mut timeEnv : Array (Expr × Expr) := #[]
    for tp in timepoints, k in [0:timepoints.size] do
      timeEnv := timeEnv.push (tp, ← mkAppM ``TimeMetaId.mk #[mkNatLit k])
    let nextTerm := binds.foldl (fun n binding => max n (binding.1 + 1)) 0
    let theory ← mkAppM ``GRuleRegistry.theory #[registry]
    let formula ← reflectFormula sig tsig registry dt binds timeEnv nextTerm timepoints.size goalTy
    let negFormula ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.false, formula]
    let tail ← mkAppOptM ``Constraint.formula #[some sig, some negFormula]
    let (eqCons, eqPfs) ← antecedentConstraints sig tsig registry dt qv iv binds timeEnv nextTerm
      timepoints.size others
    let seed ← mkSeedCtx sig (obsCons ++ eqCons) tail
    let hEvalIff ← proveFormulaEvalIff registry formula dt qv iv goalTy
    -- refinements + the open-leaf obligation, OUTSIDE the `hne` binder so the
    -- leaf goals do not capture it
    let refTy ← mkAppM ``SourceRefinement #[registry]
    let refsExpr ← Lean.Elab.Tactic.elabTerm refsStx (some (← mkAppM ``List #[refTy]))
    -- evaluate the spine, collecting open leaves
    let scrut ← match nonRedundant? with
      | none => mkAppM ``checkPlanLeaves #[registry, refsExpr, seed, planExpr]
      | some (R, _) => do
          mkAppM ``checkPlanLeavesR #[registry, refsExpr, ← criteriaData R, seed, planExpr]
    let scrutV ← kernelWhnf scrut
    let leavesExpr ← match_expr scrutV with
      | Option.some _ l => pure l
      | Option.none _ => throwError "check_open: the plan's reduction spine was rejected"
      | _ => throwError "check_open: spine evaluation stuck at{indentExpr scrutV}"
    let leaves ← peelList leavesExpr
    let litLeaves ← ((leaves.mapM (literalCtx sig)) : MetaM (Array Expr))
    -- per-leaf obligations `CtxRealized registry dt leafᵢ → False`
    let mut leafMVars : Array MVarId := #[]
    let mut leafPfs : Array Expr := #[]
    for lit in litLeaves do
      let obTy ← mkArrow
        (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, lit])
        (mkConst ``False)
      let m ← mkFreshExprMVar obTy
      leafMVars := leafMVars.push m.mvarId!
      leafPfs := leafPfs.push m
    -- `hclosed : LeavesClosed …` from the per-leaf proofs: build the
    -- `∀ l ∈ [lit₁, …], CtxRealized … l → False` proof by folding
    -- `List.forall_mem_cons` from the right, then coerce by defeq.
    let ctxTy ← mkAppM ``Ctx #[sig]
    let P ← withLocalDeclD `l ctxTy fun l => do
      mkLambdaFVars #[l]
        (← mkArrow (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, l])
          (mkConst ``False))
    let mut acc ← mkAppOptM ``List.forall_mem_nil #[some ctxTy, some P]
    let mut tailList ← mkListLit ctxTy []
    for i in [0:litLeaves.size] do
      let idx := litLeaves.size - 1 - i
      let hd := litLeaves[idx]!
      let pair ← mkAppM ``And.intro #[leafPfs[idx]!, acc]
      let iff ← mkAppOptM ``List.forall_mem_cons #[some ctxTy, some P, some hd, some tailList]
      acc ← mkAppM ``Iff.mpr #[iff, pair]
      tailList ← mkAppM ``List.cons #[hd, tailList]
    let closedTy ← match nonRedundant? with
      | none =>
          mkAppM `Tamalean.Core.Refutation.Checker.LeavesClosed
            #[registry, refsExpr, dt, seed, planExpr]
      | some (R, _) => do
          mkAppM `Tamalean.Core.Refutation.Checker.LeavesClosedR
            #[registry, refsExpr, ← criteriaData R, dt, seed, planExpr]
    -- the rebuilt obligations are validated against `LeavesClosed` by the
    -- kernel when the declaration is accepted (the hint below); checking here
    -- too would run the full spine evaluation one extra time
    let hclosed ← mkExpectedTypeHint acc closedTy
    -- by_contra wrapper, as in `check`
    let negGoal ← mkAppM ``Not #[← g2.getType]
    withLocalDeclD `hne negGoal fun hne => do
      let notEval ← withLocalDeclD `heval (← mkAppM `Tamalean.Core.TraceFormula.evalT
          #[theory, dt, formula, qv, iv]) fun heval => do
        let shallowPf ← mkAppM ``Iff.mp #[hEvalIff, heval]
        let goalPf ← match hGoal? with
          | some hGoal => mkEqMPR hGoal shallowPf
          | none => pure shallowPf
        mkLambdaFVars #[heval] (.app hne goalPf)
      let hnorm ← mkAppM `Tamalean.Core.TraceFormula.toNNF_evalT
        #[theory, formula, mkConst ``Bool.false, dt, qv, iv]
      let tailPf ← mkAppM ``Iff.mpr #[hnorm, notEval]
      let cons := (obsCons ++ eqCons).push tail
      let pfs := (obsRw ++ eqPfs).push tailPf
      let realFn ← mkRealFn registry dt qv iv seed cons pfs
      let cTy ← mkAppM ``Constraint #[sig]
      let mkAllHolds ← withLocalDeclD `tv' (← inferType qv) fun tv' =>
        withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' => do
          let body ← withLocalDeclD `c cTy fun cVar => do
            mkForallFVars #[cVar]
              (← mkArrow (← mkAppM ``Membership.mem #[seed, cVar])
                (← mkAppM `Tamalean.Core.Refutation.Checker.Constraint.holds
                  #[registry, dt, tv', iv', cVar]))
          mkLambdaFVars #[tv', iv'] body
      let innerPred ← withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' => do
        mkLambdaFVars #[iv'] (mkAllHolds.beta #[qv, iv'])
      let inner ← mkAppOptM ``Exists.intro
        #[some (mkConst ``TimeValuation), some innerPred, some iv, some realFn]
      let outerPred ← withLocalDeclD `tv' (← inferType qv) fun tv' => do
        let innerExTy ← mkAppM ``Exists #[← (do
          withLocalDeclD `iv' (mkConst ``TimeValuation) fun iv' =>
            mkLambdaFVars #[iv'] (mkAllHolds.beta #[tv', iv']))]
        mkLambdaFVars #[tv'] innerExTy
      let real ← mkAppOptM ``Exists.intro
        #[some (← inferType qv), some outerPred, some qv, some inner]
      let hrefs ← sourcesCertificate refsExpr
      let falsePf ← match nonRedundant? with
        | none =>
            mkAppM `Tamalean.Core.Refutation.Checker.leavesClosed_sound
              #[registry, refsExpr, hrefs, .fvar htr, .fvar hfu, seed, planExpr, hclosed, real]
        | some (R, hn) =>
            mkAppM `Tamalean.Core.Refutation.Checker.leavesClosedR_sound
              #[registry, refsExpr, hrefs, R, ← mkValidTrace registry dt htr hfu, .fvar hn, seed,
                planExpr, hclosed, real]
      let proof ← mkLambdaFVars #[hne] falsePf
      g2.assign (← mkAppM ``Classical.byContradiction #[proof])
    pure (leafMVars, nonRedundant?.map (·.2))
  -- interactive mode: leave the raw reflected leaf obligations as goals
  if !deReflect then
    Lean.Elab.Tactic.setGoals leafGoals.toList
    return
  -- realize each open leaf; close with the cocktail or hand over to the user
  let mut leftover : Array MVarId := #[]
  for m in leafGoals, k in [0:leafGoals.size] do
    -- the cocktail works without `hnonredundant`; the user's own leaf proofs keep it
    let m ← match hnonredundant? with
      | some hn => if partialLeaves then pure m else m.clear hn
      | none => pure m
    Lean.Elab.Tactic.setGoals [m]
    leafPreludeStx
    let realized ← Lean.Elab.Tactic.getGoals
    if realized.isEmpty then
      continue
    if partialLeaves then
      leftover := leftover ++ realized.toArray
    else
      leafCloserStx
      let remaining ← Lean.Elab.Tactic.getGoals
      unless remaining.isEmpty do
        throwError "check_open: the leaf cocktail did not close open leaf {k}:\n{
          ← remaining.mapM fun g => g.withContext do addMessageContext m!"{g}"}"
  Lean.Elab.Tactic.setGoals leftover.toList

elab "check_open_with_sources " refsStx:term " in " planStx:term : tactic =>
  checkOpenCore false true refsStx (some planStx.raw)

elab "check_open_partial_with_sources " refsStx:term " in " planStx:term : tactic =>
  checkOpenCore true true refsStx (some planStx.raw)

/-- `check_open plan [using refs]` — hybrid check: the kernel checks the plan's spine, and the
fixed leaf cocktail closes the leaves it leaves open.  Sources as for `check`. -/
syntax (name := checkOpenStx) "check_open " term (" using " term)? : tactic

/-- `check_open_partial plan [using refs]` — escape-hatch mode: verify the spine, realize every open
leaf, and leave the realized goals (`tv`, `iv`, `henv` in scope) to the user's own tactics. -/
syntax (name := checkOpenPartialStx) "check_open_partial " term (" using " term)? : tactic

macro_rules
  | `(tactic| check_open $plan) =>
      `(tactic| check_open_with_sources Tamalean.Core.DefaultSources.sources in $plan)
  | `(tactic| check_open $plan using $refs) =>
      `(tactic| check_open_with_sources $refs in $plan)
  | `(tactic| check_open_partial $plan) =>
      `(tactic| check_open_partial_with_sources Tamalean.Core.DefaultSources.sources in $plan)
  | `(tactic| check_open_partial $plan using $refs) =>
      `(tactic| check_open_partial_with_sources $refs in $plan)

end Tamalean.Core.Refutation.Checker
