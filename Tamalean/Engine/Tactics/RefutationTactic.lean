module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Engine.Proof.Checker.RedundancyChecker
public import Tamalean.Engine.Textbook.RenamingInvariance
public import Tamalean.Engine.Search.Seed
public meta import Tamalean.Engine.Proof.Checker.RefutationChecker
public meta import Tamalean.Engine.Normalized.LawfulCarrier
public meta import Tamalean.Engine.Proof.Checker.RedundancyChecker
public meta import Tamalean.Engine.Textbook.RenamingInvariance
public meta import Tamalean.Engine.Search.Seed

/-!
# Entering a property goal: the seed of a refutation

The tactics that refute a goal (`check`, `check_open_partial`, `refute_enter`, `certify`,
`certify_all_traces`, in `RefutationInteractive.lean`) start here: the goal is entered over
non-redundant traces, or over every trace (see "The traces a goal is entered over"), and
**reflected** into a seeded constraint context (`reflectSeed`), with its realization: the
negated goal realizes the seed, so a refutation of the seed closes the goal by contradiction.
That removes the per-proof boilerplate (the `set qv`, the `pat.eval qv = …` rewrites, the seed
context, and the `CtxRealized` realisation).

`certify` and `certify_all_traces` enter a goal by the seed of its lemma instead (`enterSeed`):
`Seed.seedOf φ`, which the kernel evaluates, with the theorem that a trace realizes it where it
violates the lemma (`Seed.holdsNonRedundant_of_seedOf`, `Seed.holds_of_seedOf`).  A lemma that is
not closed, or whose seed the kernel does not evaluate, is reflected, and so is every goal with
`tamalean.enterReflect` or `tamalean.seedReport`: the reflection refuses a goal of a shape the
tactics do not read, and the tactic keeps the reflected seed and its realization where the two
seeds differ (`tamalean.seedReport` reports it).

It is built **MetaM-native**: the seed `Ctx`, the `iv : TimeValuation`, the `CtxRealized` witness
(via `List.forall_mem_cons`), the `not_exists` transport and the `Classical.byContradiction`
wrapper are all constructed as `Expr`s and `assign`ed (`reflectSeed`).  The only localized tactic
is `proveEvalEq`, a `simp` sub-lemma for each `pat.eval qv = <observed>` equation.

The checker and the search read the registry's graph sources, its source tables among them, and
the handwritten graph sources of a `using` clause in front of them (`RefutationInteractive.lean`).

The plan-term reflection helpers (`collectObsPatterns`/`buildReplayQv`/`collectActionBinds`/
`rewriteWith`/`getListExprs`) read the observation patterns of a plan written by hand, so that the
seed's metavariables are the plan's.  The complete consequent is reflected to a `TraceFormula`,
negated by `TraceFormula.toNNF false`, and inserted as one formula constraint.  Consequently,
logical case splitting is recorded explicitly by `decomposeFormula` nodes in the plan instead of
being performed ad hoc by this tactic.

The antecedent's actions are seeded as observations, and its other conjuncts — message
equalities (modulo the theory), timepoint orderings, negations — are reflected like the
consequent and seeded as formulas.  Its timepoint equalities are solved first, by
substitution, as Tamarin solves an equation between temporal variables: each distinct timepoint
has one slot (`prepareAntecedent`).
-/

public meta section

open Tamalean.Spec

/-- **Report the goals whose seed is reflected**, off by default: with
`set_option tamalean.seedReport true`, `certify` and `certify_all_traces` log each goal whose seed
the seed of its lemma (`Seed.seedOf`) does not give, with both seeds; the tactic then keeps the
seed it reflects from the goal, and its own proof of the entry (`enterSeed`).  For diagnosis only:
the proof is the same. -/
register_option tamalean.seedReport : Bool := {
  defValue := false
  descr := "certify and certify_all_traces log each goal whose reflected seed the seed of its \
    lemma (Seed.seedOf) does not give, with both seeds (diagnosis only)"
}

/-- **Reflect the goal before entering it by the seed of its lemma**, off by default: `certify`
and `certify_all_traces` enter a closed lemma by `Seed.seedOf φ` (`enterSeed`), whose literal the
kernel checks; with this option they reflect the goal first too, as they did before, which refuses
a goal of a shape the reflection does not read and keeps the reflected seed where the two differ.
The reflection runs `simp` on the goal, a fixed cost of every goal.  `tamalean.seedReport`
reflects too. -/
register_option tamalean.enterReflect : Bool := {
  defValue := false
  descr := "certify and certify_all_traces reflect a closed lemma's goal before entering it by \
    the seed of its lemma, and keep the reflected seed where the two differ (as before; slower)"
}

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine
open Lean Lean.Meta Lean.Elab.Tactic Lean.Elab.Term

/-- **The registry's normalizer**, the instance of `RegistryCarrier registry` in scope: the
argument that follows the registry in every engine function and theorem about it.  The terms the
tactics build with explicit argument lists pass it. -/
def carrierE (registry : Expr) : MetaM Expr := do
  synthInstance (← mkAppM ``RegistryCarrier #[registry])

/-- **The signature of a registry and the destructors it is over**: the arguments of its type,
`@GRuleRegistry sig inst`.  The terms the tactics build with explicit argument lists pass both, the
destructors (`Destructors`) right after the signature. -/
def registrySigInst (registry : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← inferType registry)
  unless ty.isAppOfArity ``GRuleRegistry 2 do
    throwError "expected a registry, a `GRuleRegistry`, got a term of type{indentExpr ty}"
  return (ty.appFn!.appArg!, ty.appArg!)

/-- The destructors of the signature of the registry `registry` (`registrySigInst`). -/
def destructorsE (registry : Expr) : MetaM Expr :=
  return (← registrySigInst registry).2

/-- `mkAppM c args`, with the instance arguments after the last of `args` synthesized too, which
`mkAppM` leaves out: the carrier of a registry, after the registry, where the registry is the last
explicit argument (`RegistryEvidence registry`, `registry.theory`). -/
def mkAppMI (c : Name) (args : Array Expr) : MetaM Expr := do
  let mut e ← mkAppM c args
  repeat
    let .forallE _ d _ .instImplicit ← whnf (← inferType e) | break
    e := mkApp e (← synthInstance d)
  return e

-- ----------------------------------------------------------------------------
-- Plan-term reading helpers
--
-- These `Expr`-level reflection helpers read the plan a goal is checked by (`check`,
-- `check_open_partial`), for the seed's metavariables.
-- ----------------------------------------------------------------------------

/-- Destructure a concrete `List` literal `Expr` into its element `Expr`s. -/
partial def getListExprs (e : Expr) : MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``List.cons, #[_, a, tl]) => return #[a] ++ (← getListExprs tl)
  | (``List.nil, _) => return #[]
  | _ => throwError "check: expected a concrete list{indentExpr e}"

/-- Pre-order collect the *observation* action patterns of a plan — the `A` of each
`solveAction` reduction.  These are matched against the antecedent conjuncts to recover the
valuation `qv`. -/
partial def collectObsPatterns (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Array Expr) := do
  match (← whnf e).getAppFnArgs with
  | (``Refutation.Plan.reduce, args) =>
    let r ← whnf args[args.size - 2]!
    let cases := args[args.size - 1]!
    let acc ← match r.getAppFnArgs with
      | (``Refutation.Reduction.solveAction, ra) =>
        pure (acc.push (← reduce ra[ra.size - 1]!))
      | _ => pure acc
    let mut acc := acc
    for s in ← getListExprs cases do
      acc ← collectObsPatterns s acc
    return acc
  | _ => return acc

-- ----------------------------------------------------------------------------
-- Valuation recovery (match plan patterns against the observed actions)
-- ----------------------------------------------------------------------------

/-- The type of the variables of a ground term, and of a pattern. -/
private def groundE : Expr := mkConst ``Empty
private def metaE : Expr := mkConst ``TermMetaId

/-- Match a (reduced) `GTermPattern` `Expr` against a concrete `GTerm`, collecting
the bindings `metaId ↦ term` it induces.  Recurses through `func` patterns (e.g.
the nested `⟨⟨I,R⟩,n⟩` pairs of the `Running` query) so the metas buried inside
structured arguments are recovered. -/
private partial def collectTermBinds (pat term : Expr) : MetaM (Array (Nat × Expr)) := do
  match (← whnf pat).getAppFnArgs with
  | (``GTerm.metaVar, args) =>
    let idExpr ← whnf args[args.size - 1]!
    let valExpr := idExpr.getAppArgs.back!
    match ← Lean.Meta.getNatValue? (← whnf valExpr) with
    | some k => return #[(k, term)]
    | none => throwError "check: non-literal meta index{indentExpr idExpr}"
  | (``GTerm.func, pargs) =>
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
  let dflt ← mkAppOptM ``GTerm.const #[some tsig, some groundE, some (mkStrLit "")]
  let size := binds.foldl (fun m (k, _) => max m (k + 1)) 0
  let mut elems : Array Expr := Array.replicate size dflt
  for (k, t) in binds do
    elems := elems.set! k t
  let valList ← mkListLit (mkApp2 (mkConst ``GTerm) tsig groundE) elems.toList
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
kernel raises (e.g. an over-deep recursion it cannot resume).

The evaluation is not charged to the elaborator's heartbeats, as the kernel's check of a
declaration a tactic adds is not (`Leaf.mkAuxTheoremOwnBudget`): Lean counts the kernel's
allocations on the thread's counter, which the kernel itself does not limit, so the counter is put
back to where it was.  Otherwise a terminating evaluation made a later step of the tactic fail at
`maxHeartbeats`: the step cases of WireGuard's `sources`, evaluated to literal contexts when
`certify by_induction` enters them (`literalCtx`), took 204,000 heartbeats, past the default
200,000. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  let heartbeats ← IO.getNumHeartbeats
  try
    match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok e' => pure e'
    | .error _ => unlimited <| whnf e
  finally IO.setNumHeartbeats heartbeats

/-- Reflect a ground `GTerm` `Expr` into a `GTermPattern` `Expr`, matching
against the recovered bindings `binds : metaId ↦ term`: a sub-term defeq to a
bound term becomes the corresponding `.metaVar`; a `GTerm.func` recurses
structurally; a name written as one is the pattern's name; anything else is its pattern
`GTerm.toPattern`.  The match is by definitional equality against the bound terms, so the
reflected pattern evaluates back to the original term under `qv`. -/
private partial def reflectTermPat (tsig : Expr) (binds : Array (Nat × Expr)) (e : Expr) :
    MetaM Expr := do
  -- a sub-term that *is* one of the bound terms reflects to its meta variable
  for (k, t) in binds do
    if ← isDefEq e t then
      let mid ← mkAppM ``TermMetaId.mk #[mkNatLit k]
      return ← mkAppOptM ``GTerm.metaVar #[some tsig, some metaE, some mid]
  match (← whnf e).getAppFnArgs with
  | (``GTerm.func, #[_, _, f, args]) =>
    let elems ← getListExprs args
    let pats ← elems.mapM (reflectTermPat tsig binds)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GTerm.func #[some tsig, some metaE, some f, some patList]
  | _ =>
    match e.getAppFnArgs with
    | (``GTerm.fresh, #[_, _, n]) => mkAppOptM ``GTerm.fresh #[some tsig, some metaE, some n]
    | (``GTerm.const, #[_, _, s]) => mkAppOptM ``GTerm.const #[some tsig, some metaE, some s]
    | _ => mkAppM ``GTerm.toPattern #[e]

/-- Reflect a concrete `GAction` `Expr` into a `GActionPattern` `Expr`, matching
its argument terms against `binds` (`reflectTermPat`).  Used to turn the negated
reachability consequent's action `C` into a pattern `Cpat` with `Cpat.eval qv = C`. -/
private def reflectActionPat (sig tsig : Expr) (binds : Array (Nat × Expr)) (e : Expr) :
    MetaM Expr := do
  let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
  match (← whnf e).getAppFnArgs with
  | (``GAction.Fresh, #[_, _, t]) =>
    mkAppOptM ``GAction.Fresh #[some actionSig, some metaE, some (← reflectTermPat tsig binds t)]
  | (``GAction.K, #[_, _, t]) =>
    mkAppOptM ``GAction.K #[some actionSig, some metaE, some (← reflectTermPat tsig binds t)]
  | (``GAction.KU, #[_, _, t]) =>
    mkAppOptM ``GAction.KU #[some actionSig, some metaE, some (← reflectTermPat tsig binds t)]
  | (``GAction.ProtoAction, #[_, _, a, args]) =>
    let elems ← getListExprs args
    let pats ← elems.mapM (reflectTermPat tsig binds)
    let patList ← mkListLit (← mkAppM ``GTermPattern #[tsig]) pats.toList
    mkAppOptM ``GAction.ProtoAction #[some actionSig, some metaE, some a, some patList]
  | _ => throwError "check: unsupported consequent action{indentExpr e}"

/-- Prove `pat.eval qv = observed` (an `eval` equation) by discharging a fresh
metavariable with `simp` — the *only* localized tactic in `check`, used as a
sub-lemma for each observation the plan's `solveAction` reductions
name.  Returns the proof. -/
private def proveEvalEq (lhs observed : Expr) : MetaM Expr := do
  let goalTy ← mkEq lhs observed
  let mv ← mkFreshExprMVar goalTy
  let (rem, _) ← Lean.Elab.runTactic mv.mvarId!
    (← `(tactic| simp [GAction.eval, GFact.eval, GTerm.eval, List.getD,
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
legitimately contain `solveAction` reductions for observations that
were introduced by earlier reductions rather than supplied by the antecedent. -/
private partial def splitAntecedent (g : MVarId) (h : Expr) : MetaM (Array Expr) :=
  g.withContext do
    match (← whnfR (← inferType h)).getAppFnArgs with
    | (``And, _) =>
      let l ← mkAppM ``And.left #[h]
      let r ← mkAppM ``And.right #[h]
      return (← splitAntecedent g l) ++ (← splitAntecedent g r)
    | _ => return #[h]

/-- Build the realisation function `∀ c ∈ seed, c.holds registry dt qv iv π` from the
per-constraint proofs `pfs` (aligned with `seed`'s elements), nesting
`List.forall_mem_cons.mpr ⟨pf₀, … List.forall_mem_nil⟩`.  Each `pfₖ` is checked to
be defeq to its `holds` obligation (so a defeq proof — e.g. an `observed`'s
rewritten hypothesis after `iv ⟨k⟩` reduces — is accepted). -/
private def mkRealFn (registry dt qv iv π seed : Expr) (cons : Array Expr) (pfs : Array Expr) :
    MetaM Expr := do
  -- the predicate `fun c => c.holds registry dt qv iv π`
  let cTy ← inferType cons[0]!
  let pred ← withLocalDeclD `c cTy fun cVar => do
    mkLambdaFVars #[cVar]
      (← mkAppM `Tamalean.Engine.Refutation.Checker.Constraint.holds
        #[registry, dt, qv, iv, π, cVar])
  -- fold from the right: nil, then `forall_mem_cons.mpr ⟨pfₖ, acc⟩`
  let nilPf ← mkAppOptM ``List.forall_mem_nil #[some cTy, some pred]
  let mut acc := nilPf
  let mut tailList ← mkListLit cTy []
  for k in [0:cons.size] do
    let i := cons.size - 1 - k
    let c := cons[i]!
    -- coerce `pfs[i]` to the exact `holds` obligation for `c` (defeq)
    let obl ← mkAppM `Tamalean.Engine.Refutation.Checker.Constraint.holds
      #[registry, dt, qv, iv, π, c]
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
    | (`Tamalean.Engine.GRuleRegistry.actionAtIdx, args) =>
        let reg := args[args.size - 5]!
        let trace := args[args.size - 3]!
        unless (← isDefEq reg registry) && (← isDefEq trace dt) do
          throwError "check: action belongs to an unexpected registry or trace{indentExpr e}"
        pure (some (args[args.size - 2]!, args[args.size - 1]!))
    | (`Tamalean.Metatheory.GDetailedTrace.actionAtIdx, args) =>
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
and its `GTerm.toPattern` fallback captures the telescope-local `x`, which then escapes
its scope.  (Under a syntactic, identity-normalizing theory `normTerm x` reduces
to `x`, so nothing changes for those models.) -/
private def boundMsgValue (registry x : Expr) : MetaM Expr := do
  mkAppM ``GTheory.normTerm #[← mkAppMI ``GRuleRegistry.theory #[registry], x]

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
  | (``GTheory.normTerm, #[_, _, t₁, a]), (``GTheory.normTerm, #[_, _, t₂, b]) =>
      let theory ← mkAppMI ``GRuleRegistry.theory #[registry]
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
  | (`Tamalean.Engine.GTheory.TermEq, #[_, _, theory, a, b]) =>
      unless ← isDefEq theory (← mkAppMI ``GRuleRegistry.theory #[registry]) do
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
        let termTy := mkApp2 (mkConst ``GTerm) tsig groundE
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
              let termTy := mkApp2 (mkConst ``GTerm) tsig groundE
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
  let theory ← mkAppMI ``GRuleRegistry.theory #[registry]
  let eval ← mkAppM `Tamalean.Spec.TraceFormula.evalT #[theory, dt, formula, qv, iv]
  let goalTy ← mkAppM ``Iff #[eval, shallow]
  let mv ← mkFreshExprMVar goalTy
  let (rem, _) ← Lean.Elab.runTactic mv.mvarId!
    (← `(tactic| simp [$(mkCIdent `Tamalean.Spec.TraceFormula.evalT):term,
      $(mkCIdent `Tamalean.Engine.FormulaAtom.evalT):term,
      $(mkCIdent `Tamalean.Engine.GRuleRegistry.actionAtIdx):term,
      GActionPattern.evalT, GAction.eval,
      GTermPattern.evalT, GTerm.eval, VarSort.ok, TimeValuation.set,
      TermValuation.set, List.getD, Nat.not_lt,
      $(mkCIdent `Tamalean.Engine.GTheory.TermEq):term]))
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
  let theory ← mkAppMI ``GRuleRegistry.theory #[registry]
  let mut cons : Array Expr := #[]
  let mut pfs : Array Expr := #[]
  for h in others do
    let P ← instantiateMVars (← inferType h)
    let φ ← reflectFormula sig tsig registry dt binds timeEnv nextTerm nextTime P
    let hIff ← proveFormulaEvalIff registry φ dt qv iv P
    let nnf ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.true, φ]
    let hNnf ← mkAppM ``Iff.mpr
      #[← mkAppM `Tamalean.Spec.TraceFormula.toNNF_evalT
          #[theory, φ, mkConst ``Bool.true, dt, qv, iv],
        ← mkAppM ``Iff.mpr #[hIff, h]]
    let pf ← mkAppM ``Iff.mpr
      #[← mkAppM `Tamalean.Metatheory.Refutation.Checker.canonTEqAll_evalT #[theory, dt, nnf, qv, iv],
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

/-! ## The traces a goal is entered over

`certify` and the tactics that take a plan or a step by hand (`check`, `check_open_partial`,
`refute_enter` and the step tactics) refute a goal on the traces the model's
redundancy criteria `R` keep, with `checkLeafPlan` (`checkLeafPlan_sound`, and
`checkReductionR_step` for a step) and the hypothesis `hnonredundant : R.NonRedundant dt` in scope
(`enterPropertyGoal`):

* a goal stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant`,
  `TraceFormula.HoldsNonRedundant`) is entered as it is;
* a lemma over every trace, modulo the equations (`ModuloTheory.Holds`) or over normalized traces
  (`TraceFormula.Holds`), is entered through the bridge (`ModuloTheory.holds_iff_holdsNonRedundant`,
  `RedundancyCriteria.holds_iff`, proved for all criteria), which applies when the registry has a
  `HasRedundancyCriteria` instance and the formula is bridgeable (`TraceFormula.bridgeableB`: no
  `KU` action, time-guarded, closed).  `bridge?` decides it, and produces the evidence the bridge
  takes;
* where the bridge does not apply, the entry fails, before any search, and says why and what to
  do (`bridgeRejection`): state the lemma over non-redundant traces, or prove it over every trace,
  with `certify_all_traces` or by hand from `refute_enter`.

`refute_enter` does not fail there: it enters the lemma over every trace, as a lemma over the
traces no criteria keep (`RedundancyCriteria.holds_iff_none`, `enterOverNoCriteria`), and says so
in an info line; `refute_enter all_traces` enters it so even where the bridge applies
(`AllTracesEntry`).  The hypothesis in scope is then
`hnonredundant : RedundancyCriteria.none.NonRedundant dt`, which every trace has, and the step
tactics, `certify_leaf` and `refute` work there with the data of no criteria, and read only the graph sources certified over every trace (`isNoCriteria`),
as `certify_all_traces` does.

`certify_all_traces` refutes a goal on every valid trace, with `checkLeafPlan` and the data
of no criteria (`checkLeafPlan_sound_all`), and takes a lemma over every trace only
(`enterSeed` with `overEveryTrace`).

A lemma stated against the **textbook attacker** (`ModuloTheory.Holds registry.textbook φ`, or
`TraceFormula.Holds` over it), as the model's bridge gives a lemma of a model, is first
taken to the registry's normalized traces, by every tactic that enters a goal (`enterTextbook`):
through `TextbookAttacker.holds_iff` (`holdsNormalized_iff` over normalized traces), which applies
when the model has the requirements of the bridge (a `TextbookRequirements` instance, which the
frontend declares) and the formula is stuck-invariant. Where it does not apply, the entry fails
before any search and names the part that fails (`textbookRejection`).

Which traces a goal is refuted over follows from the tactic, never from a plan. -/

/-- A property goal's statement, as the tactics read it. -/
inductive PropertyStatement where
  /-- `ModuloTheory.Holds registry φ`: over every trace, modulo the equations.  The registry is
  `none` for a `TraceFormula.HoldsE` whose equations are not a registry's. -/
  | holds (registry : Option Expr) (φ : Expr)
  /-- `TraceFormula.Holds registry φ`: over every normalized trace. -/
  | holdsNormalized (registry φ : Expr)
  /-- `TraceFormula.HoldsNonRedundant registry R φ` (`ModuloTheory.HoldsNonRedundant registry φ`
  is it for the instance's criteria): over the traces the criteria `R` keep. -/
  | holdsNonRedundant (registry R φ : Expr)
  /-- Anything else. -/
  | other

/-- Unfold the head of a statement until it is one of `PropertyStatement`'s, or a lemma of a model
(`model.Holds φ`, `model.Sat ψ`, which the tactics take through the model's bridge first), or
nothing unfolds. -/
partial def exposeStatement (e : Expr) : MetaM Expr := do
  if [`Tamalean.Engine.ModuloTheory.Holds, `Tamalean.Spec.TraceFormula.HoldsE,
      `Tamalean.Spec.TraceFormula.Holds, `Tamalean.Engine.ModuloTheory.HoldsNonRedundant,
      `Tamalean.Spec.TraceFormula.HoldsNonRedundant, `Tamalean.Spec.Model.Holds,
      `Tamalean.Spec.Model.Sat].any
      e.isAppOf then
    return e
  match ← unfoldDefinition? e with
  | some e' => exposeStatement e'
  | none => return e

/-- The registry whose equations `E` is (`ModuloTheory.equations registry`), if it is one. -/
private def registryOfEquations? (E : Expr) : Option Expr :=
  if E.isAppOfArity ``Tamalean.Engine.ModuloTheory.equations 4 then some E.getAppArgs[2]! else none

/-- The criteria of a registry's `HasRedundancyCriteria` instance `inst`. -/
private def criteriaOf (registry inst : Expr) : MetaM Expr :=
  mkAppOptM `Tamalean.Metatheory.HasRedundancyCriteria.criteria
    #[none, none, some registry, none, some inst]

/-- The criteria a model declares (its registry's `HasRedundancyCriteria` instance), if it
declares any. -/
def modelCriteria? (registry : Expr) : MetaM (Option Expr) := do
  let some inst ← synthInstance? (← mkAppMI `Tamalean.Metatheory.HasRedundancyCriteria #[registry])
    | return none
  return some (← criteriaOf registry inst)

/-- The data the checker over non-redundant traces reads from the criteria `R`
(`RedundancyCriteria.checkerData`), with their evidence, which instance search finds. -/
def criteriaData (R : Expr) : MetaM Expr :=
  -- the evidence is the last argument: `mkAppOptM` synthesizes it
  mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.checkerData #[none, none, none, none, some R, none]

/-- Read a goal's statement. -/
def readStatement (t : Expr) : MetaM PropertyStatement := do
  let t ← exposeStatement (← instantiateMVars t)
  let args := t.getAppArgs
  -- the arguments after the signature: its destructors (`Destructors`), then the registry
  if t.isAppOfArity `Tamalean.Engine.ModuloTheory.Holds 5 then
    return .holds (some args[2]!) args[4]!
  if t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsE 4 then
    return .holds (registryOfEquations? args[2]!) args[3]!
  if t.isAppOfArity `Tamalean.Spec.TraceFormula.Holds 5 then
    return .holdsNormalized args[2]! args[4]!
  if t.isAppOfArity `Tamalean.Engine.ModuloTheory.HoldsNonRedundant 8 then
    return .holdsNonRedundant args[2]! (← criteriaOf args[2]! args[6]!) args[7]!
  if t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsNonRedundant 6 then
    return .holdsNonRedundant args[2]! args[4]! args[5]!
  return .other

/-- The formula evaluates to a bridgeable one (`TraceFormula.bridgeableB`), in the kernel. -/
def bridgeable (φ : Expr) : MetaM Bool := do
  return (← kernelWhnf (← mkAppM ``TraceFormula.bridgeableB #[φ])).isConstOf ``Bool.true

/-- The bridge from a lemma over every trace of a registry, with formula `φ`, to the traces the
model's criteria keep, with the evidence it takes. -/
structure BridgeEvidence where
  /-- The registry's `HasRedundancyCriteria` instance. -/
  inst : Expr
  /-- Its criteria. -/
  criteria : Expr
  /-- `hb : φ.bridgeableB = true`, by `rfl`, which the kernel checks. -/
  hb : Expr

/-- Why the bridge does not take a lemma over every trace to non-redundant traces. -/
inductive BridgeObstacle where
  /-- The model declares no redundancy criteria. -/
  | noCriteria
  /-- The formula is not bridgeable; `why` names the condition it fails. -/
  | formula (why : String)

/-- The first condition of the bridge that the formula `φ`, which is not bridgeable, fails. -/
def notBridgeable (φ : Expr) : MetaM String := do
  let isTrue := fun (e : Expr) => do return (← kernelWhnf e).isConstOf ``Bool.true
  if ← isTrue (← mkAppM ``TraceFormula.mentionsKU #[φ]) then return "its formula mentions `KU`"
  let nnf ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.true, φ]
  unless ← isTrue (← mkAppM ``NNFFormula.timeGuarded #[nnf]) do
    return "its formula has a time point that no action or equality with a guarded time point \
      guards"
  return "its formula is not closed"

/-- **The proof that the formula `φ` is bridgeable**, `hb : φ.bridgeableB = true` by `rfl`,
which the kernel checks; or the first condition of the bridge it fails (`notBridgeable`). -/
def bridgeableProof? (φ : Expr) : MetaM (Except String Expr) := do
  unless ← bridgeable φ do return .error (← notBridgeable φ)
  let hbTy ← mkEq (← mkAppM ``TraceFormula.bridgeableB #[φ]) (mkConst ``Bool.true)
  return .ok (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) hbTy)

/-- **The gate of the bridge**, for a lemma over every trace of `registry` with formula `φ`: the
evidence the bridge takes, or why it does not apply: the registry has no `HasRedundancyCriteria`
instance, or `φ` is not bridgeable.  The bridge is proved for all criteria, so the instance's
criteria are not inspected.  Every entry of a lemma over every trace goes through it. -/
def bridge? (registry φ : Expr) : MetaM (Except BridgeObstacle BridgeEvidence) := do
  let some inst ← synthInstance? (← mkAppMI `Tamalean.Metatheory.HasRedundancyCriteria #[registry])
    | return .error .noCriteria
  match ← bridgeableProof? φ with
  | .error why => return .error (.formula why)
  | .ok hb => return .ok { inst, criteria := ← criteriaOf registry inst, hb }

/-- **The error of an entry the bridge does not apply to**: `tactic` works over non-redundant
traces only, the bridge does not take the lemma there, and there are two ways forward: state the
lemma over non-redundant traces, or prove it over every trace, with `certify_all_traces` or by
hand from `refute_enter`, which enters it there (`AllTracesEntry.fallback`). -/
def bridgeRejection (tactic : String) : BridgeObstacle → MessageData
  | .formula why =>
      m!"{tactic}: this lemma is stated over every trace, and the bridge to non-redundant \
        traces does not apply to it: {why}.\n\
        `{tactic}` works over non-redundant traces only.  Either state the lemma over them, as \
        `ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over \
        every trace, with `certify_all_traces` or by hand from `refute_enter`, which enters it \
        there."
  | .noCriteria =>
      m!"{tactic}: this lemma is stated over every trace, and the bridge to non-redundant \
        traces does not apply to it: the model has no redundancy criteria (its registry has no \
        `HasRedundancyCriteria` instance).\n\
        `{tactic}` works over non-redundant traces only.  Either declare the model's criteria, \
        or state the lemma over the traces explicit criteria `R` keep, as \
        `TraceFormula.HoldsNonRedundant registry R φ`, or prove it over every trace, with \
        `certify_all_traces` or by hand from `refute_enter`, which enters it there."

/-- Close `g` by `h.mpr ?new`, for `h : A ↔ B` whose `A` is `g`'s statement; return `?new : B`. -/
private def replaceByMpr (g : MVarId) (h : Expr) : MetaM MVarId := do
  let ty ← whnfR (← inferType h)
  let some (a, b) := ty.app2? ``Iff | throwError "check: expected an equivalence{indentExpr ty}"
  unless ← isDefEq (← g.getType) a do
    throwError "check: the goal is not the statement{indentExpr a}"
  let g' ← mkFreshExprSyntheticOpaqueMVar b (← g.getTag)
  g.assign (← mkAppM ``Iff.mpr #[h, g'])
  return g'.mvarId!

/-! ### Restrictions -/

/-- The statements under restrictions (`Tamalean/Metatheory/NonRedundant/Restrictions.lean`), each with
the theorem that states it as the statement of one formula without them, and whether that formula
is `restricted` (all-traces) rather than `admitted` (exists-trace). -/
private def underStatements : List (Name × Name × Bool) :=
  [(`Tamalean.Engine.ModuloTheory.HoldsUnder, `Tamalean.Engine.ModuloTheory.holdsUnder_iff, true),
   (`Tamalean.Engine.ModuloTheory.SatUnder, `Tamalean.Engine.ModuloTheory.satUnder_iff, false),
   (`Tamalean.Spec.TraceFormula.HoldsUnder,
    `Tamalean.Spec.TraceFormula.holdsUnder_iff, true),
   (`Tamalean.Spec.TraceFormula.SatUnder,
    `Tamalean.Spec.TraceFormula.satUnder_iff, false),
   (`Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder,
    `Tamalean.Spec.TraceFormula.holdsNonRedundantUnder_iff, true),
   (`Tamalean.Spec.TraceFormula.SatNonRedundantUnder,
    `Tamalean.Spec.TraceFormula.satNonRedundantUnder_iff, false)]

/-- The elements of a list, unfolding definitions until it is a literal, or `none`. -/
private partial def listElems? (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    return (← listElems? e.appArg!).map (e.appFn!.appArg! :: ·)
  return none

/-- The conjunction of the restrictions `Rs`, as `TraceFormula.conj` builds it. -/
private def conjFormula (sig : Expr) : List Expr → Expr
  | [] => mkApp (mkConst ``TraceFormula.tt) sig
  | [r] => r
  | r :: rs => mkApp3 (mkConst ``TraceFormula.and) sig r (conjFormula sig rs)

/-- The formula `TraceFormula.restricted Rs φ` (`restricted`) or `TraceFormula.admitted Rs φ`,
written out over the elements `Rs` of the restrictions' list: `φ` for none, else their
conjunction implying `φ`, or conjoined with it. -/
private def underFormula (sig : Expr) (restricted : Bool) (Rs : List Expr) (φ : Expr) : Expr :=
  if Rs.isEmpty then φ
  else mkApp3 (mkConst (if restricted then ``TraceFormula.imp else ``TraceFormula.and)) sig
    (conjFormula sig Rs) φ

/-- Unfold the head of a statement until it is one of `underStatements`' (or nothing unfolds). -/
private partial def exposeUnder (e : Expr) : MetaM Expr := do
  if underStatements.any (e.isAppOf ·.1) then return e
  match ← unfoldDefinition? e with
  | some e' => exposeUnder e'
  | none => return e

/-- What `enterRestrictions` reads of a statement under restrictions: whether it is negated, the
equivalence that states it as the statement of one formula, that statement, whether the formula
is `restricted` (all-traces), the signature, the restrictions' elements and the formula. -/
private structure UnderParts where
  neg : Bool
  iff : Expr
  stmt : Expr
  restricted : Bool
  sig : Expr
  Rs : List Expr
  φ : Expr

/-- The parts of the goal `g` as a statement under restrictions (`UnderParts`); `none` for every
other goal. -/
private def underParts? (g : MVarId) : MetaM (Option UnderParts) := do
  let t ← instantiateMVars (← g.getType)
  let (neg, s) := if t.isAppOfArity ``Not 1 then (true, t.appArg!) else (false, t)
  let s ← exposeUnder s
  let some (_, thm, restricted) := underStatements.find? (s.isAppOf ·.1) | return none
  let h ← mkConstWithFreshMVarLevels thm
  let (args, _, ty) ← forallMetaTelescopeReducing (← inferType h)
  let some (a, b) := ty.app2? ``Iff | throwError "check: expected an equivalence{indentExpr ty}"
  unless ← isDefEq a s do throwError "check: the goal is not the statement{indentExpr a}"
  let iff ← instantiateMVars (mkAppN h args)
  let b ← instantiateMVars b
  -- the formula, the last argument of the statement, written out over the restrictions
  let some Rs ← listElems? (← instantiateMVars args[args.size - 2]!)
    | throwError "the restrictions of this statement are not a list the tactics can read\
        {indentExpr args[args.size - 2]!}"
  let sig ← instantiateMVars args[0]!
  let φ ← instantiateMVars args[args.size - 1]!
  return some { neg, iff, stmt := b, restricted, sig, Rs, φ }

/-- **Take a statement under restrictions, or its negation, to the statement of one formula**:
`ModuloTheory.HoldsUnder registry Rs φ` becomes `ModuloTheory.Holds registry (φ.restricted Rs)`
through `ModuloTheory.holdsUnder_iff`, and so for each statement of `underStatements`, with the
formula written out over the restrictions, which are its antecedent, or conjuncts (`underFormula`;
the goal changes by unfolding only).  Every tactic then reads the restrictions as part of the
lemma: formulas of its seed, and evaluated by the kernel's check of a trace.  Every other goal
is returned as it is. -/
def enterRestrictions (g : MVarId) : MetaM MVarId := do
  let some { neg, iff, stmt := b, restricted, sig, Rs, φ } ← underParts? g | return g
  let b := mkApp b.appFn! (underFormula sig restricted Rs φ)
  let g' ← mkFreshExprSyntheticOpaqueMVar (if neg then mkNot b else b) (← g.getTag)
  g.assign (← if neg then mkAppM ``mt #[← mkAppM ``Iff.mp #[iff], g']
    else mkAppM ``Iff.mpr #[iff, g'])
  return g'.mvarId!

/-- **The restrictions of an all-traces lemma under restrictions**, as `enterRestrictions` writes
them out: the signature, the restrictions' elements and the formula, for the goal `g`, a statement
`HoldsUnder registry Rs φ` (or one of its forms over normalized or non-redundant traces), not
negated; `none` for every other goal.  `certify` reads them before it enters the goal, to enter it
with the hypothesis that they hold on the trace (`enterSeed`). -/
def restrictionsOfLemma? (g : MVarId) : MetaM (Option (Expr × List Expr × Expr)) := do
  let some p ← underParts? g | return none
  if p.neg || !p.restricted then return none
  return some (p.sig, p.Rs, p.φ)

/-! ### The stuck-invariant formulas -/

/-- The kernel evaluates the Boolean `e` to `true`. -/
private def kernelTrue (e : Expr) : MetaM Bool := do
  return (← kernelWhnf e).isConstOf ``Bool.true

/-- The string literal a closed expression reduces to in the kernel, if it reduces to one. -/
private def kernelString? (e : Expr) : MetaM (Option String) := do
  match ← kernelWhnf e with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- The names of the destructors the formula `φ` applies (`TraceFormula.destructorNames`), as the
kernel evaluates them, at most `fuel` of them; one it does not reduce to a name is left out. -/
private partial def destructorNames (φ : Expr) (fuel : Nat := 16) : MetaM (List String) := do
  let rec go (l : Expr) (acc : Array String) (fuel : Nat) : MetaM (Array String) := do
    if fuel == 0 then return acc
    match_expr ← kernelWhnf l with
    | List.cons _ hd tl =>
        let acc := match ← kernelString? hd with
          | some s => acc.push s
          | none => acc
        go tl acc (fuel - 1)
    | _ => return acc
  try
    return (← go (← mkAppM `Tamalean.Spec.TraceFormula.destructorNames #[φ]) #[]
      fuel).toList
  catch _ => return []

/-- The first condition of a bridge that takes stuck-invariant formulas
(`TraceFormula.stuckInvariantB`) that the formula `φ`, which is not, fails, for a lemma stated
against `attacker`: one of the bridge to non-redundant traces (`notBridgeable`), with `false`,
then a destructor in a term, then a quantifier over public names, with `true`. -/
private def stuckInvariantFailure (φ : Expr) (attacker : String) : MetaM (String × Bool) := do
  unless ← kernelTrue (← mkAppM ``TraceFormula.bridgeableB #[φ]) do
    return (← notBridgeable φ, false)
  unless ← kernelTrue (← mkAppM ``TraceFormula.constructorOnly #[φ]) do
    let names := (← destructorNames φ).map (s!"`{·}`")
    let which := match names with
      | [] => "a destructor"
      | [n] => s!"the destructor {n}"
      | ns => s!"the destructors {", ".intercalate ns}"
    return (s!"a term of its formula applies {which}, and against {attacker} such a term can be \
      stuck", true)
  return ("its formula has a message quantifier over public names (`$x`), which tells a stuck \
    term from the public name the bridge swaps it with", true)

/-! ### The textbook attacker -/

/-- The registry whose textbook registry `registry` is (`GRuleRegistry.textbook base`, whose last
argument is the `ModuloTheory` instance of `base`), looking through reducible definitions, or
`none`. -/
def textbookRegistryBase? (registry : Expr) : MetaM (Option Expr) := do
  let r ← whnfR (← instantiateMVars registry)
  if r.isAppOfArity `Tamalean.Engine.GRuleRegistry.textbook 4 then
    return some r.appFn!.appArg!
  return none

/-- Why the bridge from the textbook attacker to the split attacker's traces does not take a
lemma. -/
inductive TextbookObstacle where
  /-- The model has no requirements for it; `why` says why (the frontend's diagnostic). -/
  | model (why : String)
  /-- The formula is not stuck-invariant; `why` names the condition it fails.  `bridgeable`: it
  fails only on a destructor or on a quantifier over public names. -/
  | formula (why : String) (bridgeable : Bool)

/-- What the obstacle says. -/
def TextbookObstacle.why : TextbookObstacle → String
  | .model why | .formula why _ => why

/-- Why the model has no requirements for the bridge from its textbook attacker: the frontend's
diagnostic (`TextbookDiagnostic`), or else that its registry has no instance. -/
def missingTextbookRequirements (base : Expr) : MetaM String := do
  if let some inst ← synthInstance? (← mkAppMI `Tamalean.Metatheory.TextbookDiagnostic #[base]) then
    if let some why ← kernelString?
        (← mkAppOptM `Tamalean.Metatheory.TextbookDiagnostic.why
          #[none, none, some base, none, some inst]) then
      return why
  return "the model has no requirements for it (its registry has no `TextbookRequirements` \
    instance, which the frontend declares for every model that meets them)"

/-- The model's `TextbookRequirements` instance, if it has one (and a `ModuloTheory` instance,
which the class takes). -/
def textbookRequirements? (base : Expr) : MetaM (Option Expr) := do
  -- the class's instance arguments come after the registry: `mkAppOptM` synthesizes them
  try
    synthInstance?
      (← mkAppOptM `Tamalean.Metatheory.TextbookRequirements #[none, none, some base, none, none, none])
  catch _ => return none

/-- **The gate of the bridge from the textbook attacker to the split attacker's traces**, for a
lemma against the textbook attacker of `base` with formula `φ`: the proof the bridge takes,
`φ.stuckInvariantB = true` by `rfl`, which the kernel checks (the model's requirements are its
`TextbookRequirements` instance, which the bridge's theorems find), or why it does not apply.  The
model is asked first: without requirements it takes no lemma at all. -/
def textbookBridge? (base φ : Expr) : MetaM (Except TextbookObstacle Expr) := do
  let some _ ← textbookRequirements? base
    | return .error (.model (← missingTextbookRequirements base))
  let stuckInvariant ← mkAppM ``TraceFormula.stuckInvariantB #[φ]
  unless ← kernelTrue stuckInvariant do
    let (why, bridgeable) ← stuckInvariantFailure φ "the textbook attacker"
    return .error (.formula why bridgeable)
  return .ok (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq stuckInvariant (mkConst ``Bool.true)))

/-- **The error of an entry the bridge from the textbook attacker does not apply to**, for
`tactic`, with the ways forward: a lemma the bridge does not take is stated below the textbook
attacker, over the split attacker's non-redundant traces (where Tamarin's lemmas on `KU` belong)
or over every trace of the split attacker. -/
def textbookRejection (tactic : String) (o : TextbookObstacle) : MessageData :=
  let head := m!"{tactic}: this lemma is stated against the textbook attacker \
    (`registry.textbook`), and the bridge to the split attacker's traces, where `{tactic}` \
    works, does not apply to it: {o.why}.\n"
  match o with
  | .model _ => head ++ m!"State the lemma over the split attacker's traces \
      (`TraceFormula.Holds registry φ`), and prove it there with `{tactic}`."
  | .formula _ true => head ++ m!"Tamarin's wellformedness check rejects such a lemma too."
  | .formula _ false => head ++ m!"State the lemma below the textbook attacker: over the split \
      attacker's non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a \
      lemma on `KU` belongs, or over every trace of the split attacker \
      (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`."

/-- **Take a lemma against the textbook attacker to the split attacker's traces**:
`ModuloTheory.Holds registry.textbook φ` becomes `TraceFormula.Holds registry φ` through
`TextbookAttacker.holds_iff`, and `TraceFormula.Holds registry.textbook φ` becomes the same
through `TextbookAttacker.holdsNormalized_iff`, where the gate lets it (`textbookBridge?`); where
it does not, the goal is refused (`textbookRejection`).  Every other goal is returned as it
is. -/
def enterTextbook (tactic : String) (g : MVarId) : MetaM MVarId := do
  let (registry, φ, normalized) ← match ← readStatement (← g.getType) with
    | .holds (some registry) φ => pure (registry, φ, false)
    | .holdsNormalized registry φ => pure (registry, φ, true)
    | _ => return g
  let some base ← textbookRegistryBase? registry | return g
  match ← textbookBridge? base φ with
  | .error o => throwError (textbookRejection tactic o)
  | .ok hφ =>
      let thm := if normalized then `Tamalean.Metatheory.TextbookAttacker.holdsNormalized_iff
        else `Tamalean.Metatheory.TextbookAttacker.holds_iff
      replaceByMpr g
        (← mkAppOptM thm #[none, none, some base, none, none, none, some φ, none, some hφ])

/-- **How an entry over non-redundant traces takes a lemma over every trace.** -/
inductive AllTracesEntry where
  /-- Through the bridge to the model's criteria, or not at all (`bridgeRejection`): `certify`,
  `check`, `check_open_partial`. -/
  | refuse
  /-- Through the bridge, and where it does not apply, over every trace (`enterOverNoCriteria`),
  with an info line that says so: `refute_enter`. -/
  | fallback
  /-- Over every trace, even where the bridge applies: `refute_enter all_traces`. -/
  | force
  deriving BEq, Inhabited

/-- **Enter a lemma over every trace as one over the traces no criteria keep**, which are every
trace: `φ.Holds registry` becomes `φ.HoldsNonRedundant registry RedundancyCriteria.none` through
`RedundancyCriteria.holds_iff_none`, after `ModuloTheory.holds_iff` for a statement modulo the
equations (`normalized = false`).  The step tactics then work on it as on any goal over
non-redundant traces, with the data of no criteria, and read the sources certified over every
trace only (`isNoCriteria`). -/
def enterOverNoCriteria (g : MVarId) (registry φ : Expr) (normalized : Bool) : MetaM MVarId := do
  let g ← if normalized then pure g else
    replaceByMpr g (← mkAppOptM `Tamalean.Engine.ModuloTheory.holds_iff
      #[none, none, some registry, none, none, none, some φ])
  replaceByMpr g (← mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.holds_iff_none
    #[none, none, some registry, none, some φ])

/-- The criteria `R` are no criteria (`RedundancyCriteria.none`): a goal over the traces they keep
is one over every trace, which `refute_enter` enters so (`enterOverNoCriteria`).  The step
tactics read only the graph sources certified over every trace there, as `certify_all_traces`
does. -/
def isNoCriteria (R : Expr) : MetaM Bool := do
  let R ← instantiateMVars R
  return R.isAppOf `Tamalean.Metatheory.RedundancyCriteria.none ||
    (← whnfR R).isAppOf `Tamalean.Metatheory.RedundancyCriteria.none

/-- A lemma over every trace of `registry`, with formula `φ`, to the checker's statement over
non-redundant traces, as `entry` says (`AllTracesEntry`): through the bridge, whose theorem `iff`
builds from the evidence of its gate, or over every trace (`enterOverNoCriteria`). -/
private def acrossBridge (tactic : String) (entry : AllTracesEntry) (g : MVarId)
    (registry φ : Expr) (normalized : Bool) (iff : BridgeEvidence → MetaM Expr) : MetaM MVarId := do
  if entry == .force then
    logInfo m!"{tactic}: entered over every trace (`all_traces`): the step tactics work with the \
      data of no redundancy criteria and the sources certified over every trace."
    return ← enterOverNoCriteria g registry φ normalized
  match ← bridge? registry φ with
  | .ok b => replaceByMpr g (← iff b)
  | .error why =>
      unless entry == .fallback do throwError (bridgeRejection tactic why)
      let why := match why with
        | .noCriteria => "the model has no redundancy criteria"
        | .formula why => why
      logInfo m!"{tactic}: entered over every trace, since the bridge to non-redundant traces \
        does not apply ({why}): the step tactics work with the data of no redundancy criteria \
        and the sources certified over every trace."
      enterOverNoCriteria g registry φ normalized

/-- Move a goal stated over non-redundant traces, or over every trace, to the checker's statement
over non-redundant traces, `φ.HoldsNonRedundant registry R`.  A lemma over every trace crosses the
bridge, through its gate (`bridge?`), or is rejected (`bridgeRejection`), or, as `entry` says,
is entered over every trace (`acrossBridge`); `tactic` names the tactic in the error. -/
private def nonRedundantTarget (tactic : String) (entry : AllTracesEntry) (g : MVarId) :
    PropertyStatement → MetaM MVarId
  | .holds (some registry) φ => do
      -- the bridge: `ModuloTheory.Holds registry φ ↔ φ.HoldsNonRedundant registry R`, with the
      -- evidence its gate produced
      acrossBridge tactic entry g registry φ false fun b =>
        mkAppOptM `Tamalean.Engine.ModuloTheory.holds_iff_holdsNonRedundant
          #[none, none, some registry, none, none, none, some b.inst, some φ, some b.hb]
  | .holdsNormalized registry φ => do
      -- the same bridge from the normalized statement: `φ.Holds registry ↔ …`
      acrossBridge tactic entry g registry φ true fun b =>
        mkAppM `Tamalean.Metatheory.RedundancyCriteria.holds_iff #[b.criteria, b.hb]
  | .holdsNonRedundant registry R φ => do
      if entry == .force then
        throwError "{tactic} all_traces: this goal is stated over the traces some redundancy \
          criteria keep, not over every trace; enter it without `all_traces`"
      g.replaceTargetDefEq
        (← mkAppM `Tamalean.Spec.TraceFormula.HoldsNonRedundant #[registry, R, φ])
  | .holds none _ =>
      throwError "{tactic}: this lemma is stated modulo equations that are not a registry's \
        (`ModuloTheory.equations registry`), and `{tactic}` works over the non-redundant traces \
        of a registry"
  | .other =>
      throwError "{tactic}: this goal is not a lemma the tactic reads: a lemma over every trace \
        (`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) or over non-redundant \
        traces (`ModuloTheory.HoldsNonRedundant registry φ`, \
        `TraceFormula.HoldsNonRedundant registry R φ`)"

/-- Close a goal `φ.HoldsNonRedundant registry R` by `HoldsNonRedundant.intro ?new`; return
`?new : ∀ dt, DetailedTraces dt → FreshUnique dt → R.NonRedundant dt → …`, the valid trace's two
hypotheses apart. -/
private def introValidTrace (g : MVarId) : MetaM MVarId := do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsNonRedundant 6 do
    throwError "check: expected a statement over non-redundant traces{indentExpr t}"
  let args := t.getAppArgs
  let intro ← mkAppOptM `Tamalean.Spec.TraceFormula.HoldsNonRedundant.intro (args.map some)
  let .forallE _ dom _ _ ← whnf (← inferType intro)
    | throwError "check: unexpected shape of `HoldsNonRedundant.intro`"
  let g' ← mkFreshExprSyntheticOpaqueMVar dom (← g.getTag)
  g.assign (mkApp intro g')
  return g'.mvarId!

/-- The proof of `registry.ValidTrace dt` from the trace hypotheses `htr` and `hfu`. -/
def mkValidTrace (registry dt : Expr) (htr hfu : FVarId) : MetaM Expr := do
  mkExpectedTypeHint (← mkAppM ``And.intro #[.fvar htr, .fvar hfu])
    (← mkAppM `Tamalean.Engine.GRuleRegistry.ValidTrace #[registry, dt])

/-- The types a formula is made of: the formula, its atoms, and their action and term patterns.
The patterns are `GAction` and `GTerm` at the variable type `TermMetaId`; `GActionPattern` and
`GTermPattern` are abbreviations of these, which `whnfR` unfolds. -/
private def formulaTypes : List Name :=
  [``TraceFormula, ``FormulaAtom, ``GAction, ``GTerm]

/-- Whether `ty`, in weak head normal form, is a type a formula is made of (`formulaTypes`):
an action or a term counts only as a pattern, with variables `TermMetaId`, so that a definition
of a ground term or action is not taken for a part of a formula. -/
private def isFormulaType (ty : Expr) : Bool :=
  ty.isAppOf ``TraceFormula || ty.isAppOf ``FormulaAtom ||
    (ty.isAppOf ``GAction || ty.isAppOf ``GTerm) &&
      ty.getAppArgs.back?.any (·.isConstOf ``TermMetaId)

/-- **The definitions by which `e` names a part of a formula**, and those by which their values
name one, transitively: every definition whose value is a formula, an atom, an action pattern or
a term pattern (`formulaTypes`), possibly after arguments.  The operations of the syntax itself
(the definitions in the namespaces of those types, `TraceFormula.toNNF` or `GTerm.subst` say,
and of the pattern abbreviations) are not names of a formula, and a recursive definition is no
name either: neither is taken. -/
private partial def formulaDefinitions (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut todo : Array Expr := #[e]
  while h : todo.size > 0 do
    let cur := todo[todo.size - 1]
    todo := todo.pop
    for c in cur.getUsedConstants do
      if seen.contains c then continue
      seen := seen.insert c
      let some (.defnInfo info) := env.find? c | continue
      if (formulaTypes ++ [``GActionPattern, ``GTermPattern]).any (·.isPrefixOf c) then continue
      let recursive := info.value.foldConsts false fun n acc =>
        acc || n == ``WellFounded.fix || n.isStr && n.getString! == "brecOn"
      if recursive then continue
      let names ← forallTelescopeReducing info.type fun _ body => do
        return isFormulaType (← whnfR body)
      if names then
        out := out.push c
        todo := todo.push info.value
  return out

/-- **Unfold the definitions by which the goal names a part of its formula**
(`formulaDefinitions`): a lemma whose formula is a named definition, say
`def execFormula : TraceFormula Sig := …`, rather than a literal or an `abbrev`, is read as the
literal.  The goal changes by unfolding only. -/
def unfoldFormulaDefinitions (g : MVarId) : MetaM MVarId := do
  let names ← formulaDefinitions (← instantiateMVars (← g.getType))
  if names.isEmpty then return g
  g.deltaTarget names.contains

/-- Unfold the interpreter in the goal `φ.evalT registry.theory dt …`, down to the property's
own propositions.  The definitions by which the goal names a part of its formula are unfolded
first (`unfoldFormulaDefinitions`). -/
private def unfoldInterpreter (g : MVarId) : TacticM MVarId := do
  let g ← unfoldFormulaDefinitions g
  try
    let (gs, _) ← Lean.Elab.runTactic g (← `(tactic|
      simp only [$(mkCIdent `Tamalean.Spec.TraceFormula.evalT):term,
        GActionPattern.evalT, GAction.eval,
        GTermPattern.evalT, GTermPattern.eval_metaVar, GTermPattern.eval_fresh,
        GTermPattern.eval_const, GTerm.eval_toPattern, GTermPattern.eval_func, List.map_cons,
        List.map_nil, VarSort.ok,
        TimeValuation.set, TermValuation.set, TraceFormula.dummyTV, TraceFormula.dummyIV,
        $(mkCIdent `Tamalean.Engine.GTheory.TermEq):term,
        $(mkCIdent `Tamalean.Engine.GRuleRegistry.actionAtIdx_eq):term,
        true_and, and_true, true_implies]))
    match gs with
    | [g'] => pure g'
    | _ => pure g
  catch _ => pure g

/-- Enter the checker's statement `φ.Holds registry` (or, `nonRedundant`,
`φ.HoldsNonRedundant registry R`): introduce the trace binders `dt`, `htr`, `hfu` (and
`hnonredundant`), unfold the interpreter, and enter the formula's universal prefix and its
antecedent. -/
def enterCheckerStatement (g : MVarId) (nonRedundant : Bool) :
    TacticM (Array FVarId × FVarId × MVarId) := do
  let g ← if nonRedundant then introValidTrace g
    else try g.deltaTarget (· == `Tamalean.Spec.TraceFormula.Holds) catch _ => pure g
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

/-- **The checker's statement of a property goal**, for `tactic`: over non-redundant traces,
`φ.HoldsNonRedundant registry R`, a statement over them as it is, a lemma over every trace through
the bridge, where it applies, and an error that says what to do where it does not (see "The traces
a goal is entered over"); over every trace (`overEveryTrace`, for `certify_all_traces`),
`φ.Holds registry`, `ModuloTheory.Holds registry φ` through `ModuloTheory.holds_iff`, which is
where the registry's faithfulness to its equations is spent.  A lemma against the textbook
attacker is taken to the registry's normalized traces first (`enterTextbook`), and a lemma under
restrictions is first the lemma of one formula (`enterRestrictions`). -/
def checkerGoal (tactic : String) (overEveryTrace : Bool) (g : MVarId)
    (entry : AllTracesEntry := .refuse) : Lean.Elab.Tactic.TacticM MVarId := do
  let g ← enterRestrictions g
  let g ← enterTextbook tactic g
  unless overEveryTrace do
    return ← nonRedundantTarget tactic entry g (← readStatement (← g.getType))
  -- a goal stated by name (the `abbrev` a `.spthy` lemma becomes) is first unfolded to the
  -- statement it names, so that the rewrite finds it
  let g ← g.replaceTargetDefEq (← exposeStatement (← instantiateMVars (← g.getType)))
  match ← readStatement (← g.getType) with
  | .holds (some _) _ =>
      let (gs, _) ← Lean.Elab.runTactic g
        (← `(tactic| rw [$(mkCIdent `Tamalean.Engine.ModuloTheory.holds_iff):term]))
      match gs with
      | [g'] => pure g'
      | _ => throwError "certify_all_traces: the modulo-E bridge did not leave a single goal"
  | .holdsNormalized .. => pure g
  | _ => throwError "certify_all_traces: the goal is not a lemma over every trace \
      (`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`)"

/-- **Enter a property goal over non-redundant traces**, for `tactic`: its checker's statement
(`checkerGoal`), whose trace binders `dt`, `htr`, `hfu` are introduced, and
`hnonredundant : R.NonRedundant dt`; then the interpreter is unfolded, and exactly the formula's
universal prefix and its antecedent are introduced (`introPrefixAndAntecedent`): the consequent
stays the goal, whatever its shape.

Returns the introduced free variables (so the caller can find `DetailedTraces`, `FreshUnique`
and `NonRedundant` by type), the antecedent hypothesis, and the resulting goal. -/
def enterPropertyGoal (tactic : String) (g : MVarId) (entry : AllTracesEntry := .refuse) :
    Lean.Elab.Tactic.TacticM (Array FVarId × FVarId × MVarId) := do
  enterCheckerStatement (← checkerGoal tactic false g entry) (nonRedundant := true)

/-- The hypothesis `hn : R.NonRedundant dt` among `fvars`, with its criteria `R`: the hypotheses
of a goal entered over non-redundant traces. -/
def nonRedundantHyp? (fvars : Array FVarId) : MetaM (Option (Expr × FVarId)) := do
  for f in fvars do
    let ty ← instantiateMVars (← f.getType)
    if ty.isAppOfArity `Tamalean.Metatheory.RedundancyCriteria.NonRedundant 6 then
      return some (ty.getAppArgs[4]!, f)
  return none

/-- `e` with each argument whose type is not the type its head's binder states ascribed that type
(`mkExpectedTypeHint`).  Instance search unifies an argument with an instance's binder at the
binder's type, and unfolds no definition there: the fresh-names requirements a model without
theory symbols passes to `Builtin.criteria`, `.ofConstruction c`, have the type the binder states,
`R.deduction.deduction`, only once the definition of `R` is unfolded. -/
def ascribeArgs (e : Expr) : MetaM Expr := do
  let mut fty ← inferType e.getAppFn
  let mut args := #[]
  for a in e.getAppArgs do
    let .forallE _ d b _ ← whnf fty | return e
    let a' ← if (← instantiateMVars (← inferType a)) == d then pure a else mkExpectedTypeHint a d
    args := args.push a'
    fty := b.instantiate1 a
  return mkAppN e.getAppFn args

/-- An instance of the certificate class `cls` for `e`, or for `e` with its head unfolded: a
certificate instance names the data it certifies (a model's list of sources, a lemma's
constructor), while the tactics may hold the data under another name (`DefaultGraphSources.sources`
names its instance's list, a constant names its value).  Each round unfolds the head of `e` once
(a class projection of an instance, else a definition), at most `fuel` times, and tries `e` as it
is and with its arguments at the types its head's binders state (`ascribeArgs`).  `pre` are the
arguments the class takes before `e` (the traces a certificate over a set of traces is
about). -/
partial def findCertificate (cls : Name) (e : Expr) (fuel : Nat := 8) (pre : Array Expr := #[]) :
    MetaM (Option Expr) := do
  let inst? ← synthInstance? (← mkAppM cls (pre.push e))
  let inst? ← if inst?.isSome then pure inst? else do
    let e' ← ascribeArgs e
    if e' == e then pure none else synthInstance? (← mkAppM cls (pre.push e'))
  if inst?.isSome || fuel == 0 then return inst?
  let proj? ← unfoldProjInst? e
  let next? ← if proj?.isSome then pure (proj?.map (·.headBeta)) else unfoldDefinition? e
  next?.elim (pure none) fun e' => findCertificate cls e' (fuel - 1) pre

/-- The lists a list is appended from: `l₁`, …, `lₙ` for `l₁ ++ … ++ lₙ`. -/
partial def appendParts (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HAppend.hAppend 6 then
    appendParts e.getAppArgs[4]! ++ appendParts e.getAppArgs[5]!
  else #[e]

/-- An entered goal, reflected into its seed context. -/
structure ReflectedSeed where
  /-- The signature, the registry and the trace of the goal's `DetailedTraces` hypothesis. -/
  sig : Expr
  registry : Expr
  dt : Expr
  /-- The trace's hypotheses `registry.DetailedTraces dt` and `dt.FreshUnique`. -/
  htr : FVarId
  hfu : FVarId
  /-- The seed: the antecedent's observations, its other conjuncts, and the negated consequent
  in NNF, as one formula. -/
  seed : Expr
  /-- Close the entered goal by contradiction: the goal's negation realizes the seed, and
  `refute real` is the proof of `False` from `real : CtxRealized registry dt seed`. -/
  close : (Expr → MetaM Expr) → MetaM Unit

/-- **Reflect an entered goal into its seed.**  `g2` is the goal `enterPropertyGoal` left, with the
free variables `fvars` and the antecedent `hAnd` it introduced; `obsPats` are the observation
patterns of the plan the goal is proved by (`collectObsPatterns`; none without a plan).  Runs in
`g2`'s context.  Errors are reported as `tactic`'s. -/
def reflectSeed (tactic : String) (g2 : MVarId) (fvars : Array FVarId) (hAnd : FVarId)
    (obsPats : Array Expr) : MetaM ReflectedSeed := do
  let mut htr? : Option FVarId := none
  let mut hfu? : Option FVarId := none
  for f in fvars do
    match (← whnfR (← f.getType)).getAppFnArgs with
    | (`Tamalean.Engine.GRuleRegistry.DetailedTraces, _) => htr? := some f
    | (`Tamalean.Metatheory.GDetailedTrace.FreshUnique, _) => hfu? := some f
    | _ => pure ()
  let some htr := htr? | throwError "{tactic}: no `DetailedTraces` hypothesis in scope"
  let some hfu := hfu? | throwError "{tactic}: no `FreshUnique` hypothesis in scope"
  let htrArgs := (← htr.getType).getAppArgs
  -- `@DetailedTraces sig inst registry carrier dt`
  let sig := htrArgs[0]!
  let registry := htrArgs[2]!
  let dt := htrArgs[4]!
  let actionSig ← mkAppM ``GProtocolSignature.toGActionSignature #[sig]
  let tsig ← mkAppM ``GActionSignature.toGTermSignature #[actionSig]
  -- The antecedent: its observations, its other conjuncts, and one slot per timepoint,
  -- its timepoint equalities solved by substitution (`prepareAntecedent`).  Some observation-
  -- consuming plan nodes can refer to actions introduced by earlier reductions, so the number
  -- of observation patterns is not in general the number of antecedent conjuncts.
  let ante ← prepareAntecedent g2 registry dt (Expr.fvar hAnd) fvars
  let (obs, observeds, others) := (ante.obs, ante.observeds, ante.others)
  -- Recover `qv` by matching each observation pattern against its conjunct.
  --
  -- A later reduction may consume an observation introduced by the plan itself
  -- (for example `openExistsAction K(s)` followed by `solveAction` on `K(s)`).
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
    let termTy := mkApp2 (mkConst ``GTerm) tsig groundE
    let mut nextId := 0
    for f in fvars do
      if ← isDefEq (← whnfR (← f.getType)) termTy then
        -- The property's outer message binders are `allM`s of the reflected
        -- formula, so — exactly as for an inner quantifier (`boundMsgValue`) —
        -- the goal never mentions `f` bare: every occurrence is
        -- `registry.theory.normTerm f`, the value `evalT`'s `tv.set` records.
        -- Binding the bare `f` makes `reflectTermPat` miss every occurrence and
        -- fall back to `GTerm.toPattern`, which no plan pattern can match.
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
    let aEval ← mkAppM ``GAction.eval #[pat, qv]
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
  let theory ← mkAppMI ``GRuleRegistry.theory #[registry]
  let formula ← reflectFormula sig tsig registry dt binds timeEnv nextTerm timepoints.size goalTy
  let negFormula ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.false, formula]
  let tail ← mkAppOptM ``Constraint.formula #[some sig, some negFormula]
  let (eqCons, eqPfs) ← antecedentConstraints sig tsig registry dt qv iv binds timeEnv nextTerm
    timepoints.size others
  let seed ← mkSeedCtx sig (obsCons ++ eqCons) tail
  let hEvalIff ← proveFormulaEvalIff registry formula dt qv iv goalTy
  -- `by_contra`: introduce `hne : ¬ goal`, build `False`, abstract, and assign
  -- `Classical.byContradiction`.
  let close := fun (refute : Expr → MetaM Expr) => g2.withContext do
    let negGoal ← mkAppM ``Not #[← g2.getType]
    withLocalDeclD `hne negGoal fun hne => do
      -- `hne` and the theory-aware reflection bridge realise the negated formula.
      let notEval ← withLocalDeclD `heval (← mkAppM `Tamalean.Spec.TraceFormula.evalT
          #[theory, dt, formula, qv, iv]) fun heval => do
        let shallowPf ← mkAppM ``Iff.mp #[hEvalIff, heval]
        let goalPf ← match hGoal? with
          | some hGoal => mkEqMPR hGoal shallowPf
          | none => pure shallowPf
        mkLambdaFVars #[heval] (.app hne goalPf)
      let hnorm ← mkAppM `Tamalean.Spec.TraceFormula.toNNF_evalT
        #[theory, formula, mkConst ``Bool.false, dt, qv, iv]
      let tailPf ← mkAppM ``Iff.mpr #[hnorm, notEval]
      let cons := (obsCons ++ eqCons).push tail
      let pfs := (obsRw ++ eqPfs).push tailPf
      -- `fun π => realFn π : ∀ π, ∀ c ∈ seed, c.holds registry dt qv iv π`: the seed's
      -- constraints read no provider assignment
      let natE := Lean.mkConst ``Nat
      let piTy ← mkArrow natE (← mkArrow natE (← mkAppM ``Option #[← mkAppM ``Prod #[natE, natE]]))
      let realFn ← withLocalDeclD `π piTy fun π => do
        mkLambdaFVars #[π] (← mkRealFn registry dt qv iv π seed cons pfs)
      -- `CtxRealized.of_trace htr qv iv realFn : CtxRealized registry dt seed`, with a provider
      -- assignment of the trace (`providers_exist`)
      let real ← mkAppOptM `Tamalean.Metatheory.Refutation.Checker.CtxRealized.of_trace
        #[some sig, none, some registry, none, some dt, some seed, some (.fvar htr), some qv, some iv,
          some realFn]
      let proof ← mkLambdaFVars #[hne] (← refute real)
      g2.assign (← mkAppM ``Classical.byContradiction #[proof])
  return { sig, registry, dt, htr, hfu, seed, close }

/-!
## Reading literal terms back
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
partial def kernelNormalize (e : Expr) : MetaM Expr := do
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

/-- Reduce one leaf constraint to the constructor form the step tactics and the leaf
tactics read (`Leaf.realizeLeaf` states its meaning from it).  The rule of a node is exempt: it
is an opaque atom to the leaf automation, and normalizing it would inflate every occurrence into
a full rule literal. -/
private def literalConstraint (c : Expr) : MetaM Expr := do
  let c ← kernelWhnf c
  match_expr c with
  | Constraint.node sig slot n =>
      let n ← kernelWhnf n
      let n ← match_expr n with
        | Node.mk sig' lr inst => pure (mkAppN n.getAppFn #[sig', lr, ← kernelNormalize inst])
        | _ => pure n
      return mkAppN c.getAppFn #[sig, ← kernelNormalize slot, n]
  | _ => kernelNormalize c

/-- Rebuild a context as a literal list of reduced constraints. -/
def literalCtx (sig ctx : Expr) : MetaM Expr := do
  let cons ← peelList ctx
  let cons ← cons.mapM literalConstraint
  let cTy ← mkAppM ``Constraint #[sig]
  mkListLit cTy cons.toList

/-- **The seed of the lemma of a checker's statement** (`checkerGoal`), as the kernel evaluates
`Seed.seedOf φ` (`literalCtx`), with the statement's signature, registry, criteria (none over
every trace) and formula; `none` when the statement is not one, or the kernel does not evaluate it
to a literal list. -/
def seedOfStatement? (t : Expr) : MetaM (Option (Expr × Expr × Option Expr × Expr × Expr)) := do
  let t ← instantiateMVars t
  let some (sig, registry, R?, φ) :=
      if t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsNonRedundant 6
      then some (t.getArg! 0, t.getArg! 2, some (t.getArg! 4), t.getArg! 5)
      else if t.isAppOfArity `Tamalean.Spec.TraceFormula.Holds 5
      then some (t.getArg! 0, t.getArg! 2, none, t.getArg! 4) else none
    | return none
  if φ.hasFVar || φ.hasExprMVar then return none
  try
    let seed ← mkAppOptM ``Seed.seedOf #[some sig, some φ]
    return some (sig, registry, R?, φ, ← literalCtx sig seed)
  catch _ => return none

/-- **The theorem that enters a checker's statement by the seed of its lemma**, where it applies:
`Seed.holdsNonRedundant_of_seedOf` for `φ.HoldsNonRedundant registry R` (`R? = some R`),
`Seed.holds_of_seedOf` for `φ.Holds registry` (`R? = none`), applied to the proof that `φ`'s
negation normal form is closed, which the kernel checks by evaluation; `none` where the theorem is
not in scope or `φ` is not closed. -/
def seedOfEntry? (sig registry : Expr) (R? : Option Expr) (φ : Expr) : MetaM (Option Expr) := do
  let thm := if R?.isSome then `Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_of_seedOf
    else `Tamalean.Metatheory.Refutation.Seed.holds_of_seedOf
  unless (← getEnv).contains thm do return none
  let nnf ← mkAppOptM ``TraceFormula.toNNF #[some sig, some (mkConst ``Bool.true), some φ]
  let closed ← mkAppOptM ``NNFFormula.closed #[some sig, some nnf]
  unless (← kernelWhnf closed).isConstOf ``Bool.true do return none
  let hc ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq closed (mkConst ``Bool.true))
  let args := #[some sig, none, some registry, none] ++ (R?.map some).toArray ++ #[some φ, some hc]
  return some (← mkAppOptM thm args)

/-- **Enter a checker's statement `gc` by the seed of its lemma**, with the theorem `entry` that
`seedOfEntry?` gives: `gc` is closed by it, and the goal left is `CtxRealized registry dt seed →
False`, with the trace's hypotheses `dt`, `htr`, `hfu` (and, `nonRedundant`, `hnonredundant`) in
scope, where `seed` is a literal the kernel evaluates `seedOf φ` to. -/
def enterBySeedOf (gc : MVarId) (nonRedundant : Bool) (entry registry seed : Expr) :
    MetaM MVarId := do
  let .forallE _ hTy _ _ ← whnf (← inferType entry)
    | throwError "check: unexpected shape of the entry{indentExpr entry}"
  let h ← mkFreshExprSyntheticOpaqueMVar hTy (← gc.getTag)
  gc.assign (mkApp entry h)
  -- exactly the trace binders: `dt`, `htr`, `hfu`, and, over non-redundant traces, `hnonredundant`
  let (fvars, g) ← h.mvarId!.introN 3
  let g ← if nonRedundant then pure (← g.intro `hnonredundant).2 else pure g
  g.withContext do
    let leafTy ← mkArrow
      (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, .fvar fvars[0]!, seed])
      (mkConst ``False)
    g.replaceTargetDefEq leafTy

/-- **Whether the registry has a source table refined under restrictions**
(`DefaultGraphSourcesUnderRestrictions`, which `source_table with` registers for lemmas under
restrictions): only then does `certify` enter a goal under restrictions with the hypothesis that
they hold on its trace, so that the entry of every other goal is as it was. -/
def hasRestrictedTable (registry : Expr) : MetaM Bool := do
  let cls := `Tamalean.Metatheory.Refutation.Checker.DefaultGraphSourcesUnderRestrictions
  unless (← getEnv).contains cls do return false
  try
    let ty ← mkAppOptM cls #[none, none, some registry, none]
    return (← synthInstance? ty).isSome
  catch _ => return false

/-- **Enter a goal under restrictions by its seed, with the restrictions on its trace**: for the
checker's statement `gc`, `(φ.restricted Rs).HoldsNonRedundant registry R` with the formula written
out over the elements `Rs` (`enterRestrictions`), through
`Seed.holdsNonRedundant_restricted_of_seedOf`.  The goal left is `CtxRealized registry dt seed →
False`, as `enterBySeedOf` leaves it, with `hrestrictions : registry.RestrictionsHold Rs dt` in
scope after `hnonredundant`: a trace that realizes the seed satisfies the restrictions.  `none`
where the registry has no table refined under restrictions (`hasRestrictedTable`), or where the
theorem does not apply; the caller then enters the goal as before. -/
def enterBySeedOfRestricted? (gc : MVarId) (registry : Expr) (R? : Option Expr)
    (restricted? : Option (Expr × List Expr × Expr)) (seed : Expr) : MetaM (Option MVarId) := do
  let some R := R? | return none
  let some (sig, Rs, φ) := restricted? | return none
  let thm := `Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_restricted_of_seedOf
  unless (← getEnv).contains thm do return none
  unless ← hasRestrictedTable registry do return none
  let RsE ← mkListLit (mkApp (mkConst ``TraceFormula) sig) Rs
  let ψ := mkApp3 (mkConst `Tamalean.Spec.TraceFormula.restricted) sig RsE φ
  let nnf ← mkAppOptM ``TraceFormula.toNNF #[some sig, some (mkConst ``Bool.true), some ψ]
  let closed ← mkAppOptM ``NNFFormula.closed #[some sig, some nnf]
  unless (← kernelWhnf closed).isConstOf ``Bool.true do return none
  let hc ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq closed (mkConst ``Bool.true))
  let entry ←
    mkAppOptM thm #[some sig, none, some registry, none, some R, some RsE, some φ, some hc]
  let .forallE _ hTy body _ ← whnf (← inferType entry)
    | throwError "check: unexpected shape of the entry{indentExpr entry}"
  -- the entry proves the checker's statement: its formula is `φ.restricted Rs`, written out
  unless ← isDefEq body (← gc.getType) do return none
  let h ← mkFreshExprSyntheticOpaqueMVar hTy (← gc.getTag)
  gc.assign (mkApp entry h)
  -- the trace binders `dt`, `htr`, `hfu`, `hnonredundant`, and `hrestrictions`
  let (fvars, g) ← h.mvarId!.introN 3
  let (_, g) ← g.intro `hnonredundant
  let (_, g) ← g.intro `hrestrictions
  g.withContext do
    let leafTy ← mkArrow
      (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, .fvar fvars[0]!, seed])
      (mkConst ``False)
    return some (← g.replaceTargetDefEq leafTy)

/-- **Enter a goal and its seed**: the goal left is `CtxRealized registry dt seed → False`, with the
trace's hypotheses in scope; over non-redundant traces (`enterPropertyGoal`, with `hnonredundant`),
or over every trace (`overEveryTrace`, for `certify_all_traces`).  Nothing
is checked: the seed is the goal, which a plan closes (`checkLeafPlan_sound`, or
`checkLeafPlan_sound_all` over every trace).

The seed is the seed of the lemma, `Seed.seedOf φ`, as the kernel evaluates it, and the entry is
the theorem that a trace realizes it where it violates the lemma (`Seed.holdsNonRedundant_of_seedOf`,
`Seed.holds_of_seedOf`).  The goal is still entered and reflected first (`reflectSeed`), which
refuses a goal of a shape the tactics do not read, as before, and the two seeds are compared: they
are one up to how their type parameters are written, and the goal keeps the reflected literal.
Where the two seeds differ, or the lemma is not closed, the tactic keeps the reflected seed and its
own proof of the entry, and `tamalean.seedReport` reports a difference.

`restricted?` holds the restrictions of a lemma under restrictions, read before they were written
into its formula (`restrictionsOfLemma?`): where the registry has a table refined under
restrictions, the goal is entered with the hypothesis that they hold on the trace
(`enterBySeedOfRestricted?`). -/
def enterSeed (tactic : String) (overEveryTrace : Bool := false)
    (restricted? : Option (Expr × List Expr × Expr) := none) :
    Lean.Elab.Tactic.TacticM Unit := do
  let gc ← checkerGoal tactic overEveryTrace (← getMainGoal)
  let nonRedundant := !overEveryTrace
  let ofLemma? ← seedOfStatement? (← gc.getType)
  -- a closed lemma is entered by the seed of its lemma, which the kernel checks, without
  -- reflecting the goal first (`tamalean.enterReflect`)
  let opts ← getOptions
  unless tamalean.enterReflect.get opts || tamalean.seedReport.get opts do
    if let some (sig, registry, R?, φ, seed) := ofLemma? then
      if let some entry ← seedOfEntry? sig registry R? φ then
        if let some g ← enterBySeedOfRestricted? gc registry R? restricted? seed then
          Lean.Elab.Tactic.setGoals [g]
          return
        Lean.Elab.Tactic.setGoals [← enterBySeedOf gc nonRedundant entry registry seed]
        return
  let saved ← saveState
  let (fvars, hAnd, g2) ← enterCheckerStatement gc nonRedundant
  let (s, reflected) ← g2.withContext do
    let s ← reflectSeed tactic g2 fvars hAnd #[]
    pure (s, ← literalCtx s.sig s.seed)
  if let some (sig, registry, R?, φ, seed) := ofLemma? then
    -- the two literals differ at most in how their type parameters are written
    if seed == reflected || (← isDefEq seed reflected) then
      -- the seed of the lemma is the reflected one: the entry is the theorem on it, and the goal
      -- keeps the reflected literal, which the kernel checks to be `seedOf φ`
      if let some entry ← seedOfEntry? sig registry R? φ then
        saved.restore
        -- under restrictions, with them on the trace, where the registry has a table refined
        -- under restrictions
        if let some g ← enterBySeedOfRestricted? gc registry R? restricted? reflected then
          Lean.Elab.Tactic.setGoals [g]
          return
        Lean.Elab.Tactic.setGoals [← enterBySeedOf gc nonRedundant entry registry reflected]
        return
    else if tamalean.seedReport.get (← getOptions) then
      logInfo m!"{tactic}: the seed of the lemma differs from the reflected seed, which the \
        tactic keeps.\nThe seed of the lemma:{indentExpr seed}\nThe reflected seed:\
        {indentExpr reflected}"
  let leaf ← g2.withContext do
    let leafTy ← mkArrow
      (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[s.registry, s.dt, reflected])
      (mkConst ``False)
    let leaf ← mkFreshExprSyntheticOpaqueMVar leafTy
    -- the goal's negation realizes the seed, which the leaf refutes
    s.close fun real => pure (mkApp leaf real)
    pure leaf.mvarId!
  Lean.Elab.Tactic.setGoals [leaf]

/-- `enterSeed` over every trace, for `certify_all_traces`. -/
def enterSeedOverEveryTrace : Lean.Elab.Tactic.TacticM Unit :=
  enterSeed "certify_all_traces" (overEveryTrace := true)

end Tamalean.Engine.Refutation.Checker

/-! ## The goals the step tactics work on

`refute_enter` leaves goals `CtxRealized registry dt ctx → False` with the hypothesis
`hnonredundant : R.NonRedundant dt` in scope; the step tactics, the leaf tactics and `certify`
read them so. -/

namespace Tamalean.Engine.Refutation.Interactive

open Lean Lean.Meta Tamalean.Engine.Refutation.Checker

/-- The criteria `R` and the hypothesis `hnonredundant : R.NonRedundant dt` of an interactive
goal: `refute_enter` enters every goal over non-redundant traces, and the step tactics check
their reductions and plans over them.  A goal without the hypothesis is not one they work on. -/
def recoverNonRedundantHyp : MetaM (Expr × FVarId) := do
  let mut fvars := #[]
  for ldecl in (← getLCtx) do
    unless ldecl.isImplementationDetail do fvars := fvars.push ldecl.fvarId
  let some found ← nonRedundantHyp? fvars
    | throwError "no `NonRedundant` hypothesis in scope: the step tactics work over \
        non-redundant traces, on a goal `refute_enter` produced"
  return found

/-- Read `(sig, registry, dt, ctx)` out of an interactive goal of the shape
`⊢ CtxRealized registry dt ctx → False`. -/
def parseInteractiveGoal (g : MVarId) : MetaM (Expr × Expr × Expr × Expr) := do
  let tgt ← whnfR (← g.getType)
  let .forallE _ dom body _ := tgt
    | throwError "expected a goal `CtxRealized … → False`, got{indentExpr tgt}"
  unless body.isConstOf ``False do
    throwError "expected the goal's codomain to be `False`, got{indentExpr tgt}"
  -- `CtxRealized` is the proof library's, so it is named by its literal name
  let dom := (← whnfR dom).cleanupAnnotations
  if dom.isAppOfArity `Tamalean.Metatheory.Refutation.Checker.CtxRealized 6 then
    let args := dom.getAppArgs
    return (args[0]!, args[2]!, args[4]!, args[5]!)
  throwError "expected the goal's hypothesis to be `CtxRealized …`, got{indentExpr dom}"

/-- The constraints `cs` that `keep` keeps, as a literal list, with the proof that it is a
sublist of the literal list of `cs` (`List.Sublist`, built constructor by constructor, so the
kernel checks it by matching). -/
def sublistE (cTy : Expr) (cs : List Expr) (keep : List Bool) : MetaM (Expr × Expr) := do
  let mut sub := mkApp (mkConst ``List.nil [Level.zero]) cTy
  let mut full := mkApp (mkConst ``List.nil [Level.zero]) cTy
  let mut pf := mkApp (mkConst ``List.Sublist.slnil [Level.zero]) cTy
  for (c, k) in (cs.zip keep).reverse do
    let full' := mkApp3 (mkConst ``List.cons [Level.zero]) cTy c full
    if k then
      pf := mkAppN (mkConst ``List.Sublist.cons_cons [Level.zero]) #[cTy, sub, full, c, pf]
      sub := mkApp3 (mkConst ``List.cons [Level.zero]) cTy c sub
    else
      pf := mkAppN (mkConst ``List.Sublist.cons [Level.zero]) #[cTy, sub, full, c, pf]
    full := full'
  return (sub, pf)

end Tamalean.Engine.Refutation.Interactive
