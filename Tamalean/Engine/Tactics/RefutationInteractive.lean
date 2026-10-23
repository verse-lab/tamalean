import Tamalean.Engine.Tactics.LeafAutomation
import Tamalean.Engine.Tactics.RegistryRecord
import Tamalean.Engine.Tactics.WitnessTactic
import Tamalean.Engine.Search.Driver
import Tamalean.Engine.Search.SearchGoals
import Tamalean.Engine.Search.Elimination
import Tamalean.Engine.Search.SolvedForm
import Tamalean.Engine.Proof.Checker.LemmaReuse
import Tamalean.Engine.Syntax.ProbeSymEq

/-!
# Interactive refutation tactics — the plan as a tactic language

Where `check`/`check_open` check a whole `Plan` value at once, these
tactics expose the checker's **per-step transition** as individual Lean tactics,
so a refutation is built one reduction at a time with the constraint store visible
in the info view.  Every plan and every step is checked with an explicit case for every case of
every reduction (`checkLeafPlan`, `checkReductionR_step`): the kernel runs a closer only where a
leaf needs a reflected one, and closes the others in Lean's context.

## Basic tactics (one reduction ↦ one tactic)

* `refute_enter [using refs]` — reflect a `tamarinProperty` goal into its seed
  constraint context and hand it back as `⊢ CtxRealized registry dt ctx → False`
  (`handPlanCore`, with the plan of one leaf).
  The goal is entered over non-redundant traces, with `hnonredundant` in scope, which every
  tactic below needs.
* `rstep r [using refs]` — apply one `Reduction`, every case explicit: a case the search's
  syntactic closer closes is closed at once in Lean's context, and every other is a subgoal;
  backed by the verified `checkReductionR_step`.
* `rclose [using refs]` — close the current leaf if a closer of the search closes it, as a plan of
  one leaf (`closeWithLeafPlan`).
* `realize` / `grind_leaf` (`LeafAutomation.lean`) — turn the current leaf into ordinary Lean
  hypotheses; `grind_leaf` then closes it with `omega` and `grind`.

## Combinators (the greedy strategy, run from the live goal)

The interactive analogue of the plan search's greedy driver (`Search.goGreedyMin`).  They
read the reflected `ctx` back out of the goal and ask the search, compiled, what that driver
does there; only its answer, a literal reduction or a literal plan, goes into the proof.  A plan
the search gives comes with an explicit leaf for every case, each hinted (`LeafPlan`,
`Search.leafHint`): the kernel checks it with `checkLeafPlan`, and the leaves hinted to Lean's
context are closed there (`closeWithLeafPlan`).

* `chase [using refs]` — one greedy node action: close if possible (directly or via
  the saturation suffix), else apply the first accepted chase move; a stuck node
  reports its dead end (`Search.nodeFailure`).
* `close_suffix [using refs]` (or `saturate`) — run the saturation suffix
  (`tryCloseSuffixMin`) and close if it reaches a contradiction.
* `refute [using refs]` — run the greedy driver to completion; leaves genuinely stuck leaves
  as open reflected goals for `realize`/`rstep` to finish.
* `certify_leaf [fuel] [using refs] [with lemmas]` — seed the lemmas into the current leaf,
  synthesize the rest of it with compiled, untrusted search, emit the resulting plan as a
  literal term with an explicit leaf for every case, have the kernel check it with
  `checkLeafPlan`, and close in Lean's context the leaves the search hints there.

## Over every trace

* `certify_all_traces [fuel] [using refs] [with lemmas]` — `certify` for a lemma over every
  trace, proved there: the search runs without redundancy criteria, and the kernel checks its
  plan with `checkLeafPlan` and the data of no criteria.  It only proves, and has no step
  tactics.

All soundness rests on verified lemmas: `checkReductionR_step` for a step, `checkLeafPlan_sound`
for a plan, and `checkLeafPlan_sound_all` over every trace.  The search (`RefutationSearch`) stays untrusted — it only
*chooses* moves and hints, running compiled in the elaborator, and none of its code appears in a
proof: every applied step is re-checked by the kernel, and every leaf closed in Lean's context is
a theorem the kernel checks.
-/

/-- **Development mode**, off by default.  With `set_option tamalean.nativeCheck true`, the
tactics that close a goal with a plan (`certify`, `certify_all_traces`, `certify_leaf`,
`close_suffix`, `saturate`, `refute`, bare `chase` when it closes the leaf, and `rclose`) have
compiled code check the plan, as `native_decide` does, instead of the kernel.  The search and the
plan are the same; only who checks the plan changes.  The proof then relies on the Lean
compiler — `#print axioms` lists a `native_decide` axiom — and every use logs a warning.  Meant
for iterating on a slow proof: no theorem that stays should use it.  (`check <plan>`, `check_open`
and `refute_enter` have their plans checked by the kernel; so is a step tactic's single
reduction.  The leaves in Lean's context are theorems the kernel checks either way.) -/
register_option tamalean.nativeCheck : Bool := {
  defValue := false
  descr := "development mode: the refutation tactics check the plans they close goals with by \
    compiled code, as `native_decide` does, instead of the kernel; the proof then relies on the \
    Lean compiler, and every use logs a warning"
}

/-- Whether the search sends the leaves only a closer of the theory closes to Lean's context when
the registry's theory has a lemma set there (`withTheoryLeaves`).  `false` keeps them with their
reflected closers, for measurements. -/
register_option tamalean.certifyTheoryLeaves : Bool := {
  defValue := true
  descr := "certify sends a theory's leaves to Lean's context when the theory has a lemma set \
    there (false: they keep their reflected closers; for measurements)"
}

/-- Whether the search substitutes a context's definitions as soon as it has them
(`Reduction.substitute`, `CriteriaData.eagerSubstitution`), as it does for every model.
`false` keeps the search that restates facts along an equation, for measurements. -/
register_option tamalean.certifySubstitution : Bool := {
  defValue := true
  descr := "certify substitutes a context's definitions as soon as it has them (false: it \
    restates facts along an equation, as before; for measurements)"
}

/-- **Plan statistics**, off by default: with `set_option tamalean.certifyStats true`, `certify`,
`certify_all_traces` and `certify_leaf` log the size of the plan they check (its nodes, its eager
splits, `Reduction.kuImplicit`, and its merges, `Reduction.kuUnique` and `Reduction.kdUnique`)
and whether it is checked over every trace or over non-redundant traces, and its census: its
nodes by reduction kind, and the `substitute` steps right after the use of a source case or a
table entry (`Search.LeafAcc.tally`).  For a trace `certify`
builds (an attack, or the witness of an exists-trace lemma), they log its length and the time
the kernel takes to check it, and for a goal the trace proves, the trace.
For measurements only: the proof is the same. -/
register_option tamalean.certifyStats : Bool := {
  defValue := false
  descr := "`certify` and `certify_leaf` log the size of the plan they check, and whether it is \
    checked over every trace or over non-redundant traces; for a trace `certify` builds, its \
    length and the kernel's time (measurements only)"
}

/-- PROBE (pr5-prep, not for a PR): the sources `certify_all_traces` reads.  `families`: as
today; `depth0`: a structural frontend model's every-trace table of the depth-0 unfolding;
`cap`: its deep every-trace table without the entries of more than two cases; `none`: no source,
no table, no graph source (unless a `using` clause names some). -/
register_option tamalean.probe.timing : Bool := {
  defValue := false
  descr := "PROBE: log the search's and the closing's time of certify and certify_all_traces"
}

/-- PROBE (every-trace-speed, not for a PR): the compiled search compares the symbols of a
generated signature natively (`Tamalean.Core.Probe.scalarDecEq`). -/
register_option tamalean.probe.nativeSymEq : Bool := {
  defValue := false
  descr := "PROBE: the compiled search compares the symbols of a generated signature natively"
}

register_option tamalean.probe.allTraces : String := {
  defValue := "families"
  descr := "PROBE: the sources certify_all_traces reads (families, depth0, cap, none)"
}

namespace Tamalean.Core.Refutation.Checker

variable {Sig : Tamalean.Core.GProtocolSignature}

/-- PROBE (pr5-prep, not for a PR): the every-trace table of the depth-0 unfolding, which
`certify_all_traces` reads under `tamalean.probe.allTraces "depth0"`.  (Here, not in
`GraphSources.lean`, so that the probe does not rebuild the checker.) -/
class ProbeGraphSourcesDepth0 (registry : Tamalean.Core.GRuleRegistry Sig) where
  sources : List (GraphSource Sig)

/-- PROBE (pr5-prep, not for a PR): the every-trace table without the entries of more cases
than `tamalean.probe.sourceTableMaxCases`, which `certify_all_traces` reads under
`tamalean.probe.allTraces "cap"`. -/
class ProbeGraphSourcesCap (registry : Tamalean.Core.GRuleRegistry Sig) where
  sources : List (GraphSource Sig)

/-- PROBE (every-trace-speed, not for a PR): the every-trace table of the shallow unfolding (the
goal, its `KD` premise and the chain; no premise of the sending step), which `certify_all_traces`
reads under `tamalean.probe.allTraces "shallow"`. -/
class ProbeGraphSourcesShallow (registry : Tamalean.Core.GRuleRegistry Sig) where
  sources : List (GraphSource Sig)

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Interactive

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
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
    | (`Tamalean.Core.GRuleRegistry.DetailedTraces, _) => htr? := some ldecl.fvarId
    | (`Tamalean.Core.GDetailedTrace.FreshUnique, _)   => hfu? := some ldecl.fvarId
    | _ => pure ()
  let some htr := htr? |
    throwError "no `DetailedTraces` hypothesis in scope — is this a refutation goal produced by `refute_enter`?"
  let some hfu := hfu? | throwError "no `FreshUnique` hypothesis in scope"
  return (htr, hfu)

/-- The search's copy of the criteria data `D` for `registry`, with the flag the registry's
theory sets, through its `Leaf.LeafTheory` instance (which the frontend emits): `theoryLeaves`,
when there is an instance, so that the theory has a lemma set for Lean's context and the oracle
sends the leaves only a closer of the theory closes there (`Search.leafHint`).  The search
substitutes a context's definitions as soon as it has them, for every model
(`CriteriaData.eagerSubstitution`), unless `tamalean.certifySubstitution` is off.  The checker
reads neither flag. -/
def withTheoryLeaves (registry D : Expr) : MetaM Expr := do
  let D ← if tamalean.certifySubstitution.get (← getOptions) then pure D
    else mkAppM ``CriteriaData.withoutEagerSubstitution #[D]
  let cls := `Tamalean.Core.Refutation.Leaf.LeafTheory
  unless (← getEnv).contains cls do return D
  let sig := (← whnfR (← inferType registry)).appArg!
  match ← synthInstance? (mkApp2 (mkConst cls) sig registry) with
  | none => return D
  | some _ =>
      if tamalean.certifyTheoryLeaves.get (← getOptions)
        then mkAppM ``CriteriaData.withTheoryLeaves #[D] else pure D

/-- The data of the criteria the search runs with at an interactive goal (`CriteriaData`): that
of the criteria of `hnonredundant`, over whose traces the goal was entered, with the flag of the
registry's theory (`withTheoryLeaves`).  The search splits
the pairs they make it split eagerly, and merges and orders as they let it. -/
def searchCriteria : MetaM Expr := do
  let (R, _) ← recoverNonRedundantHyp
  withTheoryLeaves (← inferType R).appArg! (← criteriaData R)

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

/-- The constructors that make a lemma from its proof, each with its certificate, which takes the
same arguments. -/
private def lemmaConstructors : List (Name × Name) :=
  [(`Tamalean.Core.ReusableLemma.ofHolds, `Tamalean.Core.ReusableLemma.ofHolds_holds),
    (`Tamalean.Core.ReusableLemma.ofModuloHolds, `Tamalean.Core.ReusableLemma.ofModuloHolds_holds),
    (`Tamalean.Core.ReusableLemma.ofFullAttacker,
      `Tamalean.Core.ReusableLemma.ofFullAttacker_holds)]

/-- A proof that the lemma `e` holds, from an instance of `CertifiedLemma` or from the constructor
it is made by (`lemmaConstructors`), unfolding its definition at most `fuel` times. -/
private partial def lemmaCertificate? (e : Expr) (fuel : Nat) : MetaM (Option Expr) := do
  let inst? ← synthInstance? (← mkAppM `Tamalean.Core.CertifiedLemma #[e])
  if inst?.isSome then
    return some (← mkAppOptM `Tamalean.Core.CertifiedLemma.holds #[none, none, some e, inst?])
  let f := e.getAppFn
  let cert? := lemmaConstructors.find? (some ·.1 == f.constName?)
  if let some (_, cert) := cert? then
    return some (mkAppN (.const cert f.constLevels!) e.getAppArgs)
  if fuel == 0 then return none
  (← unfoldDefinition? e).elim (pure none) fun e' => lemmaCertificate? e'.headBeta (fuel - 1)

/-- **The certificate of a lemma** `L`, a proof of `L.Holds`: an instance of `CertifiedLemma`
for `L`, or, for `L` or its definition unfolded to a constructor that makes a lemma from its proof
(`lemmaConstructors`), that constructor's certificate. -/
def lemmaCertificate (L : Expr) : MetaM Expr := do
  let pf ← (← lemmaCertificate? L 8).getDM <| throwError
    "reuse: no certificate for the lemma{indentExpr L}\n\
      Make it with `ReusableLemma.ofFullAttacker` from its proof against the full attacker \
      (`ofModuloHolds` or `ofHolds` from one against the registry's), or register \
      `instance : CertifiedLemma <lemma> := ⟨<proof that it holds>⟩`."
  -- the certificate of the unfolded lemma, stated for `L`
  mkExpectedTypeHint pf (← mkAppM `Tamalean.Core.ReusableLemma.Holds #[L])

/-- Seed every lemma of `lemmasExpr` into the current refutation goal: each is added as a
formula constraint, its variables moved above the context's (`ReusableLemma.seed`, with the
lemma's certificate).  A lemma the context already holds (`ReusableLemma.seededIn`) is
skipped. -/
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
        (← mkArrow (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, newCtx])
          (mkConst ``False))
      g.assign (← mkAppM `Tamalean.Core.ReusableLemma.seed
        #[L, ← lemmaCertificate L, mkNatLit offM, mkNatLit offT, .fvar htr, .fvar hfu, m])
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
current refutation goal, skipping those it already holds: the entry of `certify`, and of
`certify_leaf` on a leaf. -/
def seedWithClause (lemmasStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let lemmasExpr ← g.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal g
    elabLemmas registry lemmasStx?
  seedLemmasCore lemmasExpr

/-- Fold `List.forall_mem_cons` from the right to package the proofs `pfs[i] : P elems[i]` into
the membership form `∀ x ∈ elems, P x`, for a predicate `P` over `ty` and the literal list of
`elems`. -/
def mkMemForallOf (ty P : Expr) (elems pfs : Array Expr) : MetaM Expr := do
  let mut acc ← mkAppOptM ``List.forall_mem_nil #[some ty, some P]
  let mut tailList ← mkListLit ty []
  for i in [0:elems.size] do
    let idx := elems.size - 1 - i
    let hd := elems[idx]!
    let pair ← mkAppM ``And.intro #[pfs[idx]!, acc]
    let iff ← mkAppOptM ``List.forall_mem_cons #[some ty, some P, some hd, some tailList]
    acc ← mkAppM ``Iff.mpr #[iff, pair]
    tailList ← mkAppM ``List.cons #[hd, tailList]
  return acc

/-- Fold `List.forall_mem_cons` from the right to package per-successor proofs
`pfs[i] : CtxRealized registry dt litCtxs[i] → False` into the membership form
`∀ ctx' ∈ litCtxs, CtxRealized registry dt ctx' → False` that
`checkReductionR_step`'s `hcases` argument expects. -/
def mkMemForall (registry dt sig : Expr) (litCtxs pfs : Array Expr) : MetaM Expr := do
  let ctxTy ← mkAppM ``Ctx #[sig]
  let P ← withLocalDeclD `l ctxTy fun l => do
    mkLambdaFVars #[l]
      (← mkArrow (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, l])
        (mkConst ``False))
  mkMemForallOf ctxTy P litCtxs pfs

/-- The development mode's proof of `chk = true`, for `chk` the decision of the check of a plan
(`checkLeafPlan … = some leaves`) (`tamalean.nativeCheck`): compiled code
evaluates the check, as `native_decide` does, and a `native_decide` axiom records its result.
Logs the warning every use must carry. -/
def nativeCheckPlan (chk : Expr) : MetaM Expr := do
  logWarning "tamalean.nativeCheck: this proof relies on the Lean compiler (development mode)"
  match ← nativeEqTrue `native_decide chk with
  | .success prf => return prf
  | .notTrue =>
      throwError "tamalean.nativeCheck: compiled code rejects the plan (`checkLeafPlan`); \
        this is a search bug — without the option the kernel reports the same rejection"

/-- What became of one case of a step (`applyReductionCore`). -/
inductive CaseOutcome where
  /-- The case is a goal: the search does not judge it closed. -/
  | goal (g : MVarId)
  /-- The search judged the case closed by the syntactic closer, and it is closed in Lean's
  context. -/
  | closed
  /-- The search judged the case closed by the syntactic closer, and `omega` and `grind` do not
  close it: it is a goal, realized. -/
  | gap (realized : MVarId)

/-- Apply one reduction `rExpr` to leaf `g : CtxRealized registry dt ctx → False`, with every
case of it as a goal `CtxRealized registry dt caseᵢ → False`, in its order.  A case the search
judges closed by the syntactic closer (`Search.prunedCase`, the cases a plan of the search has no
sub-plan for) is closed at once in Lean's context (`Leaf.closeLeaf`); the others are left.
Assumes it runs inside `g.withContext`.  Fails if the reduction does not apply.  This is the
verified core of `rstep`.

The reduction is checked over non-redundant traces, with `checkReductionR`, through
`checkReductionR_step`: the kernel evaluates no closer. -/
def applyReductionCore (g : MVarId) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (refsExpr rExpr : Expr) : TacticM (Array CaseOutcome) := do
  let (R, hn) ← recoverNonRedundantHyp
  let scrut ← mkAppM ``checkReductionR #[registry, refsExpr, ← criteriaData R, ctx, rExpr]
  let scrutV ← kernelWhnf scrut
  let ctxsExpr ← match_expr scrutV with
    | Option.some _ l => pure l
    | Option.none _ =>
        throwError "this reduction does not apply to the current context{indentExpr rExpr}"
    | _ => throwError "reduction evaluation got stuck at{indentExpr scrutV}"
  let litCtxs ← ((← peelList ctxsExpr).mapM (literalCtx sig) : MetaM (Array Expr))
  let litList ← mkListLit (← mkAppM ``Ctx #[sig]) litCtxs.toList
  let hred ← unlimited <| mkDecideProof (← mkEq scrut (← mkAppM ``Option.some #[litList]))
  let cache ← leafCacheFor registry (some R)
  let mut outcomes : Array CaseOutcome := #[]
  let mut pfs : Array Expr := #[]
  for lit in litCtxs do
    let m ← mkFreshExprMVar
      (← mkArrow (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, lit])
        (mkConst ``False))
    pfs := pfs.push m
    -- compiled: the search's judgement, which only decides whether to try Lean's automation
    if ← evalBool (← mkAppM ``Search.prunedCase #[registry, lit]) then
      match ← Leaf.closeLeaf cache m.mvarId! with
      | .closed => outcomes := outcomes.push .closed
      | .failed realized _ => outcomes := outcomes.push (.gap realized)
    else outcomes := outcomes.push (.goal m.mvarId!)
  let hcases ← mkMemForall registry dt sig litCtxs pfs
  let hrefs ← sourcesCertificateOn R refsExpr
  g.assign (← mkAppM `Tamalean.Core.Refutation.Checker.checkReductionR_step
    #[registry, refsExpr, R, hrefs, ← mkValidTrace registry dt htr hfu, .fvar hn, ctx, rExpr,
      litList, hred, hcases])
  return outcomes

/-- The goals a step leaves: its open cases, and the cases the search judged closed that Lean's
automation does not close, realized. -/
def CaseOutcome.goals (os : Array CaseOutcome) : List MVarId :=
  os.toList.filterMap fun
    | .goal g | .gap g => some g
    | .closed => none

/-! ## Rebuilding the search's answers as terms

A transported `LeafPlanD` (or `RedD`, `FactD`, a context) is decoded **here**, in the elaborator,
into a literal `LeafPlan Sig`.  Decoding inside the checked expression instead would hand the
kernel a suspended computation rather than a value, and every structural inspection
`checkLeafPlan` makes would re-reduce it (measured on the old checker: 10 s becomes minutes).

Protocol symbols are the one part a meta-program cannot spell: the search names a symbol by its
position in one of the registry's tables (`symbolTableE`), and the term is the table's entry.  The
kernel evaluates each table once per tactic call, entry by entry and only as far as a lookup
needs (`symAt`), and not at all for a registry with a record (`RegistryRecord`), whose tables were
evaluated when the model was defined. -/

private def natE (n : Nat) : Expr := mkNatLit n

/-- A literal list of the terms `es`, of elements of type `ty`. -/
def listE (ty : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkAppN (mkConst ``List.cons [Level.zero]) #[ty, e, acc])
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- The symbol tables of a registry, for rebuilding what the search returns. -/
structure SymCtx where
  tacticName : String
  sig : Expr
  actionSig : Expr
  tsig : Expr
  funs : Expr
  facts : Expr
  actions : Expr
  /-- The registry's rules. -/
  rules : Expr
  /-- For each table tag (`symbolTableE`), the entries the kernel has evaluated so far, in order,
  and the rest of the table, still to evaluate (`none`: the entries are the whole table). -/
  peeled : IO.Ref (Std.HashMap Nat (Array Expr × Option Expr))

/-- The entry at position `i` of the table `tbl`, whose tag is `tag`: the term of the symbol the
search names by `i`.  The kernel evaluates the table one entry after the other, as far as `i`, and
the entries stay in `sc` for the later lookups of the call. -/
private def symAt (sc : SymCtx) (tag : Nat) (tbl : Expr) (i : Nat) : MetaM Expr := do
  let (known, rest?) := (← sc.peeled.get)[tag]?.getD (#[], some tbl)
  if h : i < known.size then return known[i]
  let mut known := known
  let mut rest? := rest?
  while known.size ≤ i do
    let some rest := rest? | break
    match_expr ← kernelWhnf rest with
    | List.cons _ hd tl => known := known.push hd; rest? := some tl
    | List.nil _ => rest? := none
    | _ => throwError "{sc.tacticName}: the kernel's evaluation of a symbol table of the \
        registry gets stuck at{indentExpr rest}"
  sc.peeled.modify (·.insert tag (known, rest?))
  match known[i]? with
  | some e => return e
  | none => throwError "{sc.tacticName}: symbol {i} is not in the registry's table"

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

/-- A term pattern the search returns, rebuilt as a literal term. -/
partial def patE (sc : SymCtx) : Checker.PatD → MetaM Expr
  | .metaVar n => return mkAppN (mkConst ``GTermPattern.metaVar) #[sc.tsig, termIdE n]
  | .fresh n => return mkAppN (mkConst ``GTermPattern.fresh) #[sc.tsig, natE n]
  | .const s => return mkAppN (mkConst ``GTermPattern.const) #[sc.tsig, mkStrLit s]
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
  | .freshUnique n => do
      return mkAppN (mkConst ``Reduction.freshUnique) #[sc.sig, ← patE sc n]
  | .openExistsAction f => do
      return mkAppN (mkConst ``Reduction.openExistsAction) #[sc.sig, ← fmlE sc f]
  | .decomposeFormula f => do
      return mkAppN (mkConst ``Reduction.decomposeFormula) #[sc.sig, ← fmlE sc f]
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
  | .splitEq a b => do
      return mkAppN (mkConst ``Reduction.splitEq) #[sc.sig, termIdE a, termIdE b]
  | .consumerCollide n chain off => do
      let cs ← chain.mapM (factE sc)
      return mkAppN (mkConst ``Reduction.consumerCollide)
        #[sc.sig, ← patE sc n, listE (mkApp (mkConst ``GFactPattern) sc.sig) cs, natE off]
  | .splitAtoms l r => do
      return mkAppN (mkConst ``Reduction.splitAtoms) #[sc.sig, ← patE sc l, ← patE sc r]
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
  | .kuImplicit t j => do
      return mkAppN (mkConst ``Reduction.kuImplicit) #[sc.sig, ← patE sc t, timeE j]
  | .kuUnique t i j => do
      return mkAppN (mkConst ``Reduction.kuUnique) #[sc.sig, ← patE sc t, timeE i, timeE j]
  | .kdUnique t i j => do
      return mkAppN (mkConst ``Reduction.kdUnique) #[sc.sig, ← patE sc t, timeE i, timeE j]
  | .kdBeforeKu t i j => do
      return mkAppN (mkConst ``Reduction.kdBeforeKu) #[sc.sig, ← patE sc t, timeE i, timeE j]
  | .producerAt F slot => do
      return mkAppN (mkConst ``Reduction.producerAt) #[sc.sig, ← factE sc F, timeE slot]
  | .splitNotBefore i j =>
      return mkAppN (mkConst ``Reduction.splitNotBefore) #[sc.sig, timeE i, timeE j]
  | .chainStep s k t l =>
      return mkAppN (mkConst ``Reduction.chainStep) #[sc.sig, timeE s, natE k, timeE t, natE l]
  | .constructionNormal s =>
      return mkAppN (mkConst ``Reduction.constructionNormal) #[sc.sig, timeE s]
  | .nodeEq s t => return mkAppN (mkConst ``Reduction.nodeEq) #[sc.sig, timeE s, timeE t]
  | .solvePremise t l =>
      return mkAppN (mkConst ``Reduction.solvePremise) #[sc.sig, timeE t, natE l]
  | .solveAction s A => do
      return mkAppN (mkConst ``Reduction.solveAction) #[sc.sig, timeE s, ← actE sc A]
  | .edgeUnique e₁ e₂ =>
      let edgeE := fun (e : Nat × Nat × Nat × Nat) =>
        mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TimeMetaId)
          (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat)
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TimeMetaId) (mkConst ``Nat)))
          (timeE e.1)
          (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat)
            (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``TimeMetaId) (mkConst ``Nat))
            (natE e.2.1)
            (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``TimeMetaId) (mkConst ``Nat)
              (timeE e.2.2.1) (natE e.2.2.2)))
      return mkAppN (mkConst ``Reduction.edgeUnique) #[sc.sig, edgeE e₁, edgeE e₂]
  | .variants l r => do
      return mkAppN (mkConst ``Reduction.variants) #[sc.sig, ← patE sc l, ← patE sc r]
  | .irreducibleEq l r p q => do
      return mkAppN (mkConst ``Reduction.irreducibleEq)
        #[sc.sig, ← patE sc l, ← patE sc r, ← patE sc p, ← patE sc q]
  | .substitute x t => do
      return mkAppN (mkConst ``Reduction.substitute) #[sc.sig, termIdE x, ← patE sc t]
  | .solveFor l r x t => do
      return mkAppN (mkConst ``Reduction.solveFor)
        #[sc.sig, ← patE sc l, ← patE sc r, termIdE x, ← patE sc t]
  | .defVariants x t => do
      return mkAppN (mkConst ``Reduction.defVariants) #[sc.sig, termIdE x, ← patE sc t]
  | .sortVariants fresh t => do
      let cond := if fresh then ``GTermCondition.isFresh else ``GTermCondition.isConst
      return mkAppN (mkConst ``Reduction.sortVariants)
        #[sc.sig, mkAppN (mkConst cond) #[sc.tsig, ← patE sc t]]
  | .normalize p q => do
      return mkAppN (mkConst ``Reduction.normalize) #[sc.sig, ← patE sc p, ← patE sc q]

private def namedCloserE : NamedCloser → Expr
  | .clashEquation => mkConst ``NamedCloser.clashEquation
  | .openContra => mkConst ``NamedCloser.openContra
  | .atomDistinct => mkConst ``NamedCloser.atomDistinct
  | .freshTwice => mkConst ``NamedCloser.freshTwice
  | .pattern k => mkApp (mkConst ``NamedCloser.pattern) (natE k)
  | .irreducibleHead => mkConst ``NamedCloser.irreducibleHead

private def leafHintE : LeafHint → Expr
  | .lean => mkConst ``LeafHint.lean
  | .closer c => mkApp (mkConst ``LeafHint.closer) (namedCloserE c)

/-- A plan with explicit leaves the search returns, rebuilt as a literal term. -/
partial def leafPlanE (sc : SymCtx) : Checker.LeafPlanD → MetaM Expr
  | .leaf h => return mkApp2 (mkConst ``LeafPlan.leaf) sc.sig (leafHintE h)
  | .reduce r cases => do
      let cs ← cases.mapM (leafPlanE sc)
      return mkAppN (mkConst ``LeafPlan.reduce)
        #[sc.sig, ← redE sc r, listE (mkApp (mkConst ``LeafPlan) sc.sig) cs]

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

/-- The symbol tables of `registry`, for rebuilding what the search returns; `tacticName` names
the tactic in errors.  The tables of a registry with a record (`registryRecord?`) start out
evaluated. -/
def mkSymCtx (tacticName : String) (sig registry : Expr) : MetaM SymCtx := do
  let actionSig := mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig
  let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature) actionSig
  let mut peeled : Std.HashMap Nat (Array Expr × Option Expr) := {}
  if let some r ← registryRecord? registry then
    for tables in r.tables, tag in [0:r.tables.size] do
      if let some entries := tables then peeled := peeled.insert tag (entries, none)
  return {
    tacticName, sig, actionSig, tsig
    funs := symbolTableE sig registry 0
    facts := symbolTableE sig registry 1
    actions := symbolTableE sig registry 2
    rules := symbolTableE sig registry 3
    peeled := ← IO.mkRef peeled }

/-- A constraint the search returns, rebuilt as a literal term; the rule of a `ruleAt` or of a
node is resolved in the registry's rule list. -/
def constraintE (sc : SymCtx) (registry : Expr) : Checker.ConstraintD → MetaM Expr
  | .formula φ => do return mkAppN (mkConst ``Constraint.formula) #[sc.sig, ← fmlE sc φ]
  | .frPremise n s => do
      return mkAppN (mkConst ``Constraint.frPremise) #[sc.sig, ← patE sc n, timeE s]
  | .factInState F s => do
      return mkAppN (mkConst ``Constraint.factInState) #[sc.sig, ← factE sc F, timeE s]
  | .premiseAt F s => do
      return mkAppN (mkConst ``Constraint.premiseAt) #[sc.sig, ← factE sc F, timeE s]
  | .isFresh t => do
      return mkAppN (mkConst ``Constraint.termCondition)
        #[sc.sig, mkAppN (mkConst ``GTermCondition.isFresh) #[sc.tsig, ← patE sc t]]
  | .isConst t => do
      return mkAppN (mkConst ``Constraint.termCondition)
        #[sc.sig, mkAppN (mkConst ``GTermCondition.isConst) #[sc.tsig, ← patE sc t]]
  | .ruleAt rule s => do
      let rules := mkAppN (mkConst ``GRuleRegistry.rules) #[sc.sig, registry]
      return mkAppN (mkConst ``Constraint.ruleAt) #[sc.sig, ← symAt sc 3 rules rule, timeE s]
  | .conclusionAt F s => do
      return mkAppN (mkConst ``Constraint.conclusionAt) #[sc.sig, ← factE sc F, timeE s]
  | .node s rule inst => do
      let rules := mkAppN (mkConst ``GRuleRegistry.rules) #[sc.sig, registry]
      let n := mkAppN (mkConst ``Tamalean.Core.Refutation.Checker.Node.mk)
        #[sc.sig, ← symAt sc 3 rules rule, ← patsE sc inst]
      return mkAppN (mkConst ``Constraint.node) #[sc.sig, timeE s, n]
  | .edge s k t l =>
      return mkAppN (mkConst ``Constraint.edge) #[sc.sig, timeE s, natE k, timeE t, natE l]
  | .chain s k t l =>
      return mkAppN (mkConst ``Constraint.chain) #[sc.sig, timeE s, natE k, timeE t, natE l]
  | .irreducible p => do
      return mkAppN (mkConst ``Constraint.irreducible) #[sc.sig, ← patE sc p]
  | .irreducibleAC p => do
      return mkAppN (mkConst ``Constraint.irreducibleAC) #[sc.sig, ← patE sc p]

/-- A context the search returns, rebuilt as a literal term for the kernel to evaluate on;
`tacticName` names the tactic in errors. -/
def ctxLiteral (tacticName : String) (sig registry : Expr) (ctx : List Checker.ConstraintD) :
    MetaM Expr := do
  let sc ← mkSymCtx tacticName sig registry
  return listE (mkApp (mkConst ``Constraint) sig) (← ctx.mapM (constraintE sc registry))

/-! ## Closing a leaf with a plan whose leaves are explicit -/

/-- A leaf of a plan in Lean's context, as a goal (`leafPlanProof`): `CtxRealized registry dt part
→ False` for the part of the leaf its proof reads, with the test of the search that judged the
leaf closed (`none`: a leaf of a plan given by hand that no test closes) and its position. -/
structure LeafGoal where
  goal : MVarId
  reason : Option Search.SearchCloser
  index : Nat

/-- **The kernel evaluates the Boolean `e` to `true`**, with the time it takes, in milliseconds:
its reducer alone, with no fallback (`kernelWhnf` has one). -/
def kernelAccepts (e : Expr) : MetaM (Bool × Nat) := do
  let t₀ ← IO.monoMsNow
  let ok := match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok v => v.isConstOf ``Bool.true
    | .error _ => false
  let t₁ ← IO.monoMsNow
  return (ok, t₁ - t₀)

/-- What the kernel checks a plan with (`leafPlanProof`): the registry's evidence `E`, the criteria
`R` the leaf was entered over (no criteria over every trace) with their evidence `ev`, and the data
the checker reads from them, `D`. -/
structure CheckerArgs where
  E : Expr
  R : Expr
  ev : Expr
  D : Expr

/-- The `CheckerArgs` of a leaf entered over the traces the criteria `criteria?` keep
(`leafPlanProof`); `none`: over every trace. -/
def checkerArgs (sig registry : Expr) (criteria? : Option Expr) : MetaM CheckerArgs := do
  -- the registry's evidence, which the checker reads (`RegistryEvidence`)
  let E ← synthInstance (← mkAppM ``RegistryEvidence #[registry])
  let noCriteria ← mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some registry]
  let R := criteria?.getD noCriteria
  let ev ← synthInstance (← mkAppM `Tamalean.Core.Refutation.Checker.ReductionEvidence #[R])
  let D := mkAppN (mkConst `Tamalean.Core.RedundancyCriteria.checkerData) #[sig, registry, R, ev]
  return { E, R, ev, D }

/-- **A registry's graph sources, as a plan with them is checked** (`graphSources?`): the sources,
the source refinements the search reads beside them, the traces the certificate is over, and the
certificate, a proof of `∀ g ∈ sources, g.ExtendsOn registry NR`. -/
structure GraphData where
  sources : Expr
  refs : Expr
  NR : Expr
  cert : Expr

/-- **The source table a plan is checked with, and its certificate** (`TableCoversOn`): over the
traces the criteria `R` of `criteria?` keep, the registry's `DefaultSourceTableUnderCriteria`,
else its `DefaultSourceTable`; over every trace (`none`), the latter only.  The certificate is
the table's instance of `CertifiedSourceTable` (for any traces, `CertifiedSourceTable.coversOn`)
or, under the criteria, of `CertifiedSourceTableOn R.NonRedundant`; a table without one is an
error.  `none` where the registry has no table: the plan is checked as before tables. -/
def sourceTable? (tactic : String) (registry : Expr) (criteria? : Option Expr) :
    MetaM (Option (Expr × Expr)) := do
  if criteria?.isNone && tamalean.probe.allTraces.get (← getOptions) == "none" then return none
  let under? ← if criteria?.isSome then
      synthInstance? (← mkAppM ``DefaultSourceTableUnderCriteria #[registry])
    else pure none
  let T ← match under? with
    | some inst =>
        mkAppOptM ``DefaultSourceTableUnderCriteria.table #[none, some registry, some inst]
    | none =>
        let some inst ← synthInstance? (← mkAppM ``DefaultSourceTable #[registry])
          | return none
        mkAppOptM ``DefaultSourceTable.table #[none, some registry, some inst]
  let NR ← match criteria? with
    | some R => mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R]
    | none => do
        let sig := (← whnfR (← inferType registry)).appArg!
        let dtTy := mkApp (mkConst `Tamalean.Core.GDetailedTrace) sig
        withLocalDeclD `dt dtTy fun dt => mkLambdaFVars #[dt] (mkConst ``True)
  -- found as `findCertificate` finds a certificate of sources: for the table as the instance
  -- names it, the class projection unfolded
  let ns := `Tamalean.Core.Refutation.Checker
  if let some inst ← findCertificate (ns ++ `CertifiedSourceTable) T (pre := #[registry]) then
    return some (T, ← mkAppOptM (ns ++ `CertifiedSourceTable.coversOn)
      #[none, some registry, none, some T, some NR, some inst])
  if criteria?.isSome then
    if let some inst ← findCertificate (ns ++ `CertifiedSourceTableOn) T (pre := #[registry, NR])
    then
      return some (T, ← mkAppOptM (ns ++ `CertifiedSourceTableOn.covers)
        #[none, some registry, none, some NR, some T, some inst])
  throwError "{tactic}: no certificate for the source table{indentExpr T}\n\
    A plan that reads a table needs one: register `instance : CertifiedSourceTable registry \
    <table> := ⟨<its covering theorem>⟩` for a table certified over every trace, or \
    `instance : CertifiedSourceTableOn registry <criteria>.NonRedundant <table> := ⟨…⟩` for one \
    certified under the model's criteria (`SourceEntry.tableCoversOn`)."

/-- **The graph sources a plan is checked with**: over the traces the criteria `R` of `criteria?`
keep, the registry's `DefaultGraphSourcesUnderCriteria`, else its `DefaultGraphSources`; over
every trace (`none`), the latter only.  With them, the source refinements the search reads beside
them in place of the `DefaultSources`, and the sources' certificate over the traces the criteria
keep (every trace for `none`), a proof of `∀ g ∈ S, g.ExtendsOn registry NR`: from their instance
of `CertifiedGraphSources` (`CertifiedGraphSources.extendsOnOn`), or, under criteria, of
`CertifiedGraphSourcesOn` for `R.NonRedundant`.  The sources for the criteria are taken only
where they are certified over `R`'s traces: a file that declares criteria of its own for the model
reads its sources over every trace.  A list without a certificate is an error.  `none` where the
registry has no graph sources: the plan is checked as before them. -/
def graphSources? (tactic : String) (registry : Expr) (criteria? : Option Expr) :
    MetaM (Option GraphData) := do
  let NR ← match criteria? with
    | some R => mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R]
    | none => do
        let sig := (← whnfR (← inferType registry)).appArg!
        let dtTy := mkApp (mkConst `Tamalean.Core.GDetailedTrace) sig
        withLocalDeclD `dt dtTy fun dt => mkLambdaFVars #[dt] (mkConst ``True)
  let ns := `Tamalean.Core.Refutation.Checker
  -- the certificate of the sources `S` over the traces `NR` keeps: one over every trace, or,
  -- under criteria, one over theirs
  let certified (S : Expr) : MetaM (Option Expr) := do
    if let some cert ← findCertificate (ns ++ `CertifiedGraphSources) S (pre := #[registry]) then
      return some (← mkAppOptM (ns ++ `CertifiedGraphSources.extendsOnOn)
        #[none, some registry, none, some S, some NR, some cert])
    if criteria?.isSome then
      if let some cert ← findCertificate (ns ++ `CertifiedGraphSourcesOn) S
          (pre := #[registry, NR]) then
        return some (← mkAppOptM (ns ++ `CertifiedGraphSourcesOn.extendsOnOn)
          #[none, some registry, none, some S, some NR, some cert])
    return none
  -- the sources for the criteria, where they are certified over the traces these criteria keep
  -- (a file that declares other criteria than the model's keeps the sources over every trace)
  if criteria?.isSome then
    if let some inst ← synthInstance? (← mkAppM ``DefaultGraphSourcesUnderCriteria #[registry]) then
      let S ← mkAppOptM ``DefaultGraphSourcesUnderCriteria.sources #[none, some registry, some inst]
      if let some h ← certified S then
        return some { sources := S, NR := NR, cert := h
                      refs := ← mkAppOptM ``DefaultGraphSourcesUnderCriteria.refs
                        #[none, some registry, some inst] }
  -- PROBE (pr5-prep): the every-trace sources of the option `tamalean.probe.allTraces`
  if criteria?.isNone then
    let mode := tamalean.probe.allTraces.get (← getOptions)
    if mode == "none" then return none
    let cls? : Option (Name × Name) := match mode with
      | "depth0" => some (``ProbeGraphSourcesDepth0, ``ProbeGraphSourcesDepth0.sources)
      | "cap" => some (``ProbeGraphSourcesCap, ``ProbeGraphSourcesCap.sources)
      | "shallow" => some (``ProbeGraphSourcesShallow, ``ProbeGraphSourcesShallow.sources)
      | _ => none
    if let some (cls, proj) := cls? then
      if let some inst ← synthInstance? (← mkAppM cls #[registry]) then
        let S ← mkAppOptM proj #[none, some registry, some inst]
        let some h ← certified S
          | throwError "{tactic}: PROBE: no certificate for the probe's graph sources"
        let refs := mkApp (mkConst ``List.nil [0]) (← mkAppM ``SourceRefinement #[registry])
        return some { sources := S, refs := refs, NR := NR, cert := h }
  let some inst ← synthInstance? (← mkAppM ``DefaultGraphSources #[registry]) | return none
  let S ← mkAppOptM ``DefaultGraphSources.sources #[none, some registry, some inst]
  let refs ← mkAppOptM ``DefaultGraphSources.refs #[none, some registry, some inst]
  let some h ← certified S
    | throwError "{tactic}: no certificate for the graph sources{indentExpr S}\n\
        A plan that reads graph sources needs one: register \
        `instance : CertifiedGraphSources registry <sources> := ⟨<their certificates>⟩` for \
        sources certified over every trace, or `instance : CertifiedGraphSourcesOn registry \
        <criteria>.NonRedundant <sources> := ⟨…⟩` for sources certified under the model's \
        criteria."
  return some { sources := S, refs := refs, NR := NR, cert := h }

/-- **The source refinements a search with the graph sources `graph?` reads**: those of a `using`
clause; without one, the refinements the registry names beside its graph sources
(`DefaultGraphSources.refs`), in place of its default sources (`elabRefs`), and, under criteria,
the model's own sources for them (`DefaultSourcesUnderCriteria`) in front, which no frontend
registers: a model file that registers them asks for them. -/
def graphRefs (registry : Expr) (refsStx? : Option Syntax) (overEveryTrace : Bool)
    (graph? : Option GraphData) : TacticM Expr :=
  match refsStx?, graph? with
  | none, none => do
      -- PROBE (pr5-prep): no source refinement over every trace under `none`
      if overEveryTrace && tamalean.probe.allTraces.get (← getOptions) == "none" then
        return mkApp (mkConst ``List.nil [0]) (← mkAppM ``SourceRefinement #[registry])
      elabRefs registry none overEveryTrace
  | none, some G => do
      if overEveryTrace then return G.refs
      let some inst ← synthInstance? (← mkAppM ``DefaultSourcesUnderCriteria #[registry])
        | return G.refs
      mkAppM ``HAppend.hAppend
        #[← mkAppOptM ``DefaultSourcesUnderCriteria.sources #[none, some registry, some inst],
          G.refs]
  | _, _ => elabRefs registry refsStx? overEveryTrace

/-- **The data a plan with graph sources is checked with**: `D` with the source table `T` of
`table?` (the empty one where there is none) and the graph sources of `G`, and the table's
certificate (`TableCoversOn.nil` for the empty one), as `checkLeafPlan_sound_graph` takes them. -/
def withGraphData (sig registry D : Expr) (table? : Option (Expr × Expr)) (G : GraphData) :
    MetaM (Expr × Expr × Expr) := do
  let (T, htable) ← match table? with
    | some (T, htable) => pure (T, htable)
    | none => do
        let T := mkApp (mkConst ``List.nil [Level.zero]) (mkApp (mkConst ``SourceEntry) sig)
        pure (T, ← mkAppOptM `Tamalean.Core.Refutation.Checker.TableCoversOn.nil
          #[none, some registry, none, some G.NR])
  return (← mkAppM ``CriteriaData.withGraphSources
    #[← mkAppM ``CriteriaData.withTable #[D, T], G.sources], T, htable)

/-- A leaf of a plan in Lean's context with its obligation (`leafObligations`): the leaf as a
literal term, the proof of `CtxRealized registry dt leaf → False` from the goal of its part, and
that goal; the constraints of the part, and, when the leaf's proof reads fewer of them first, the
mask of those over the part; and the search's witness of the leaf, by the positions of the
constraints its proof reads first. -/
private structure LeafObligation where
  leaf : Expr
  proof : Expr
  goal : LeafGoal
  part : Array Expr
  narrow? : Option (List Bool)
  direct? : Option Leaf.DirectWitness

/-- The obligations of the leaves of `data` in Lean's context, in the plan's order: each leaf
rebuilt as a literal term, and its goal, which is the part of it its proof reads at most
(`Search.LeafPlanData.keepWide`, else `keep`), lifted to the leaf by `Leaf.ctxRealized_sublist`;
with the mask, over that part, of the constraints its proof reads first
(`Search.LeafPlanData.keep`), where those are fewer. -/
private def leafObligations (sc : SymCtx) (sig registry dt : Expr) (data : Search.LeafPlanData) :
    MetaM (Array LeafObligation) := do
  let cTy := mkApp (mkConst ``Constraint) sig
  let obligation := fun (l : Expr) => do
    mkArrow (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, l])
      (mkConst ``False)
  let mut obs : Array LeafObligation := #[]
  for cs in data.leaves, keep in data.keep, reason in data.reasons, k in [0:data.leaves.length] do
    let cs ← cs.mapM (constraintE sc registry)
    let leaf := listE cTy cs
    -- the part of the leaf its proof reads at most, and the narrower one it reads first: a mask
    -- over the part, when it keeps fewer constraints and none the part does not
    let wide := (data.keepWide[k]?).getD keep
    let wide := if wide.length == cs.length then wide else keep
    let narrow? := if keep.length == cs.length && (keep.zip wide).all (fun (n, w) => !n || w)
        && keep.count true < wide.count true then
        some (Search.keptWhere wide keep)
      else none
    let partCs := Search.keptWhere wide cs
    -- the witness, by the positions of the constraints the proof reads first: of `keep`'s, for
    -- the goal of those (`narrow?`), or of the part's, when the two are one
    let direct? := (data.witnesses[k]?).join.bind fun w =>
      if narrow?.isNone && keep != wide then none else
      let rank := fun (p : Nat) => (keep.take p).count true
      if !w.positions.all fun p => keep.getD p false then none else
      some <| match w with
        | .sortFunc c chain => Leaf.DirectWitness.sortFunc (rank c) (chain.map fun (e, l) => (rank e, l))
        | .alienHead e l atoms => .alienHead (rank e) l (atoms.map (·.map rank))
    let (part, hpart?) ← if wide.all id then pure (leaf, none) else do
      let (sub, pf) ← sublistE cTy cs wide
      pure (sub, some pf)
    let m ← mkFreshExprSyntheticOpaqueMVar (← obligation part)
    let proof ← match hpart? with
      | none => pure m
      | some hpart =>
          -- the leaf from its part: `fun h => m (ctxRealized_sublist hpart h)`
          withLocalDeclD `h
              (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, leaf])
            fun h => do
              mkLambdaFVars #[h] (mkApp m (mkAppN
                (mkConst `Tamalean.Core.Refutation.Leaf.ctxRealized_sublist)
                #[sig, registry, dt, part, leaf, hpart, h]))
    let lg : LeafGoal := { goal := m.mvarId!, reason, index := k }
    obs := obs.push { leaf, proof, goal := lg, part := partCs.toArray, narrow?, direct? }
  return obs

/-- A goal for the constraints of `g`'s part `part` that `mask` keeps, and the action that proves
`g` from it (`Leaf.ctxRealized_sublist`), to run once it is closed. -/
private def subGoal (sig registry dt : Expr) (part : Array Expr) (mask : List Bool) (g : MVarId) :
    MetaM (MVarId × MetaM Unit) := g.withContext do
  let cTy := mkApp (mkConst ``Constraint) sig
  let (sub, hsub) ← sublistE cTy part.toList mask
  let (_, _, _, partE) ← parseInteractiveGoal g
  let realized := fun (l : Expr) =>
    mkAppN (mkConst `Tamalean.Core.Refutation.Checker.CtxRealized) #[sig, registry, dt, l]
  let m ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (realized sub) (mkConst ``False))
  let pf ← withLocalDeclD `h (realized partE) fun h => do
    mkLambdaFVars #[h] (mkApp m (mkAppN (mkConst `Tamalean.Core.Refutation.Leaf.ctxRealized_sublist)
      #[sig, registry, dt, sub, partE, hsub, h]))
  return (m.mvarId!, g.assign pf)

/-- **Close the obligation of one leaf in Lean's context**: first from the constraints its proof
reads first, where those are fewer than its part's: by the direct proof of the search's witness
(`Leaf.closeLeafDirect`) where there is one, else by `Leaf.closeLeaf`, with `grind` alone where the
test that judged it closed compares terms (`Search.SearchCloser.comparesTerms`); then, if that
fails, from its whole part, as before.  Returns the outcome, and whether the leaf needed its whole
part. -/
private def closeObligation (cache : Leaf.Cache) (sig registry dt : Expr) (ob : LeafObligation) :
    TacticM (Leaf.Outcome × Bool) := do
  let group := ob.goal.reason == some .groupConflict
  let tryOmega := !(ob.goal.reason.map (·.comparesTerms)).getD false
  match ob.narrow? with
  | some mask =>
      let (m, finish) ← subGoal sig registry dt ob.part mask ob.goal.goal
      if let some w := ob.direct? then
        if ← Leaf.closeLeafDirect cache m w then
          finish
          return (.closed, false)
      if let .closed ← Leaf.closeLeaf cache m (group := group) (tryOmega := tryOmega) then
        finish
        return (.closed, false)
  | none =>
      if let some w := ob.direct? then
        if ← Leaf.closeLeafDirect cache ob.goal.goal w then return (.closed, false)
  let outcome ← Leaf.closeLeaf cache ob.goal.goal (group := group)
  return (outcome, ob.narrow?.isSome)

/-- The proof of `CtxRealized registry dt ctx → False` by the plan `plan` whose leaves in Lean's
context are `obs`, through `checkLeafPlan_sound` (over the traces of `criteria? = some (R, hn)`)
or `checkLeafPlan_sound_all` (`none`): the plan rebuilt as a literal term, and the premise
`checkLeafPlan … = some leaves` by `rfl`, or by compiled code under `tamalean.nativeCheck` when
`allowNative` (`leafPlanProof`). -/
private def leafPlanProofOf (sc : SymCtx) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (criteria? : Option (Expr × FVarId)) (refsExpr : Expr) (A : CheckerArgs)
    (plan : Checker.LeafPlanD) (obs : Array LeafObligation) (allowNative : Bool)
    (table? : Option (Expr × Expr) := none)
    (graph? : Option (Expr × Expr × Expr × Expr) := none) : TacticM Expr := do
  let planExpr ← leafPlanE sc plan
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let leaves := obs.map (·.leaf)
  let leavesE := listE ctxTy leaves.toList
  -- the premise: the kernel evaluates the checker and compares its obligations with `leaves`
  let lhs := mkAppN (mkConst ``checkLeafPlan) #[sig, registry, A.E, refsExpr, A.D, ctx, planExpr]
  let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``List [Level.zero]) ctxTy)
    leavesE
  let hchk ← if allowNative && tamalean.nativeCheck.get (← getOptions) then
      mkAppM ``of_decide_eq_true #[← nativeCheckPlan (← mkDecide (← mkEq lhs rhs))]
    else mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
  let hclosed ← mkMemForall registry dt sig leaves (obs.map (·.proof))
  let hv ← mkValidTrace registry dt htr hfu
  -- graph sources: the theorems that take them, with the table (the empty one where none)
  if let some (S, hS, T, htable) := graph? then
    match criteria? with
    | some (R, hn) =>
        let hrefs ← sourcesCertificateOn R refsExpr
        let evs ← synthInstance
          (← mkAppOptM `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound
            #[none, none, some R, some A.ev])
        return mkAppN (mkConst `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_graph)
          #[sig, registry, A.E, refsExpr, R, hrefs, A.ev, evs, T, htable, S, hS, dt, hv, .fvar hn,
            planExpr, ctx, leavesE, hchk, hclosed]
    | none =>
        let hrefs ← sourcesCertificate refsExpr
        return mkAppN (mkConst `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all_graph)
          #[sig, registry, A.E, refsExpr, hrefs, T, htable, S, hS, dt, hv, planExpr, ctx, leavesE,
            hchk, hclosed]
  match criteria?, table? with
  | some (R, hn), none => do
      let hrefs ← sourcesCertificateOn R refsExpr
      let evs ← synthInstance
        (← mkAppOptM `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound
          #[none, none, some R, some A.ev])
      pure (mkAppN (mkConst `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound)
        #[sig, registry, A.E, refsExpr, R, hrefs, A.ev, evs, dt, hv, .fvar hn, planExpr, ctx,
          leavesE, hchk, hclosed])
  | some (R, hn), some (T, htable) => do
      let hrefs ← sourcesCertificateOn R refsExpr
      let evs ← synthInstance
        (← mkAppOptM `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound
          #[none, none, some R, some A.ev])
      pure (mkAppN (mkConst `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_table)
        #[sig, registry, A.E, refsExpr, R, hrefs, A.ev, evs, T, htable, dt, hv, .fvar hn,
          planExpr, ctx, leavesE, hchk, hclosed])
  | none, none => do
      let hrefs ← sourcesCertificate refsExpr
      pure (mkAppN (mkConst `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all)
        #[sig, registry, A.E, refsExpr, hrefs, dt, hv, planExpr, ctx, leavesE, hchk, hclosed])
  | none, some (T, htable) => do
      let hrefs ← sourcesCertificate refsExpr
      pure (mkAppN (mkConst `Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all_table)
        #[sig, registry, A.E, refsExpr, hrefs, T, htable, dt, hv, planExpr, ctx, leavesE, hchk,
          hclosed])

/-- **The proof of a leaf by a plan whose leaves are explicit** (`LeafPlan`), as the search gives it
(`Search.LeafPlanData`): a proof of `CtxRealized registry dt ctx → False` through
`checkLeafPlan_sound`, and the goals of the plan's leaves in Lean's context (`LeafGoal`), which
the caller closes or hands on.  The plan is rebuilt as a literal term, and so are the leaves; the
premise `checkLeafPlan … = some leaves` is `rfl`, so the kernel evaluates the checker on the plan
(the reductions, and the reflected closer at each leaf that names one) and compares the
obligations it returns with the leaves.  A leaf's goal is the part of it its proof reads, lifted
to the leaf by `Leaf.ctxRealized_sublist`.  Under `tamalean.nativeCheck` compiled code proves the
premise instead (`nativeCheckPlan`), unless `allowNative` is false (a plan given by hand, and the
entry's plan of one leaf, are always checked by the kernel).

`criteria? = some (R, hn)`: the leaf is one entered over non-redundant traces, and the sources
need a certificate over every trace or over the traces `R` keeps.  `none`: one entered over every
trace (`certify_all_traces`), checked with the data of no criteria, through
`checkLeafPlan_sound_all`, and the sources need a certificate over every trace. -/
def leafPlanProof (tactic : String) (sig registry dt ctx : Expr) (htr hfu : FVarId)
    (criteria? : Option (Expr × FVarId)) (refsExpr : Expr) (data : Search.LeafPlanData)
    (allowNative : Bool := true) : TacticM (Expr × Array LeafGoal) := do
  let A ← checkerArgs sig registry (criteria?.map (·.1))
  let sc ← mkSymCtx tactic sig registry
  let obs ← leafObligations sc sig registry dt data
  let proof ← leafPlanProofOf sc sig registry dt ctx htr hfu criteria? refsExpr A data.plan obs
    allowNative
  return (proof, obs.map (·.goal))

/-- The error of a leaf the search judged closed by `reason` and sent to Lean's context, which
`omega` and `grind` do not close: the search's judgement and Lean's automation disagree.  With
`rejected = some c`: the leaf's fallback, the reflected closer `c`, does not accept it either. -/
def gapError (tactic : String) (k n : Nat) (reason : Option Search.SearchCloser)
    (realized : MVarId) (rejected : Option NamedCloser := none) : MessageData :=
  let why := match reason with
    | some c => m!"the search judged it closed (by {c.name})"
    | none => m!"it is a leaf of the plan"
  let fallback := match rejected with
    | some c => m!", and its reflected closer `{c.name}` does not accept it either"
    | none => m!""
  m!"{tactic}: leaf {k + 1} of the {n} the plan closes in Lean's context: {why}, and `omega` \
    and `grind` (with the translation lemmas `tamalean_leaf`) do not close it{fallback}, so the \
    goal is not proved.  The leaf's constraints, realized:\n{MessageData.ofGoal realized}"

/-- **Close the interactive leaf `g` with a plan whose leaves are explicit** (`leafPlanProof`):
every leaf in Lean's context is closed there (`closeObligation`, `Leaf.closeLeaf`: its
constraints as hypotheses, then `omega`, then `grind` with the translation lemmas and the lemma set
of the registry's theory), one auxiliary theorem each, and the plan is checked by the kernel.  A
leaf is proved first from the constraints the test that judged it closed needs
(`Search.leafKeep`), by one lemma where the search names the clash (`Leaf.directProof`), and from
its wider part only when those are not enough (`Search.leafKeepWide`).  The search judged every one of them closed.  One that `omega` and `grind`
do not close **falls back** to its
reflected closer, when it has one (`Search.LeafPlanData.fallbacks`: a leaf a closer modulo an
equational theory judged closed) and the kernel's evaluator accepts the leaf by it
(`kernelAccepts`): the plan hints the leaf to that closer instead (`Search.LeafPlanData.fallBack`),
and the kernel evaluates it there again when it checks the plan.  Any other is an error, with its
constraints realized (`gapError`).  Returns the plan as checked, its fallbacks taken.  `certify`,
`certify_leaf`, `rclose` and the combinators close a leaf so.

The leaf is one entered over non-redundant traces, with `hnonredundant` in scope; with
`overEveryTrace` (`certify_all_traces`), one entered over every trace.  With `table? = some (T,
htable)` the plan is checked with the source table `T` (`CriteriaData.withTable`), which the
search had too, through `checkLeafPlan_sound_table` and its certificate `htable`
(`sourceTable?`).  With `graph? = some G` it is checked with the graph sources of `G` too
(`CriteriaData.withGraphSources`), which the search had too, through `checkLeafPlan_sound_graph`
and their certificate (`graphSources?`). -/
def closeWithLeafPlan (tactic : String) (g : MVarId) (sig registry dt ctx : Expr)
    (htr hfu : FVarId) (refsExpr : Expr) (data : Search.LeafPlanData)
    (overEveryTrace : Bool := false) (table? : Option (Expr × Expr) := none)
    (graph? : Option GraphData := none) :
    TacticM Search.LeafPlanData := do
  let criteria? ← if overEveryTrace then pure none
    else pure (some (← recoverNonRedundantHyp))
  let A ← checkerArgs sig registry (criteria?.map (·.1))
  let (A, graphArgs?) ← match graph? with
    | some G => do
        let (D, T, htable) ← withGraphData sig registry A.D table? G
        pure ({ A with D }, some (G.sources, G.cert, T, htable))
    | none => match table? with
      | some (T, _) => pure ({ A with D := ← mkAppM ``CriteriaData.withTable #[A.D, T] }, none)
      | none => pure (A, none)
  let sc ← mkSymCtx tactic sig registry
  let obs ← leafObligations sc sig registry dt data
  let cache ← leafCacheFor registry (criteria?.map (·.1))
  -- the leaves in Lean's context first; a leaf they do not close, to its fallback
  let mut failed : Array Nat := #[]
  let mut provedWide := 0
  for ob in obs do
    let lg := ob.goal
    match ← profileitM Exception "tamalean leaves" (← getOptions)
      (closeObligation cache sig registry dt ob)
    with
    | (.closed, wide) => if wide then provedWide := provedWide + 1
    | (.failed realized _, _) =>
        let some c := (data.fallbacks[lg.index]?).join
          | throwError gapError tactic lg.index obs.size lg.reason realized
        let (ok, _) ← kernelAccepts
          (mkAppN (mkConst ``NamedCloser.check)
            #[sig, registry, A.E, A.D, ob.leaf, namedCloserE c])
        unless ok do throwError gapError tactic lg.index obs.size lg.reason realized (some c)
        failed := failed.push lg.index
  let data := if failed.isEmpty then data else data.fallBack failed.toList
  let data := { data with provedWide }
  let obs := obs.filter fun ob => !failed.contains ob.goal.index
  g.assign (← leafPlanProofOf sc sig registry dt ctx htr hfu criteria? refsExpr A data.plan obs
    true table? graphArgs?)
  return data

/-! ## Asking the search, compiled

The search's answers come back through `evalExpr`, which runs `Tamalean.Core`'s compiled code:
nothing the search computes is evaluated by the kernel, and none of it enters the proof. -/

private unsafe def evalNodeStepImpl (e : Expr) : MetaM (Except String Search.NodeStep) := do
  evalExpr (Except String Search.NodeStep)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Search.NodeStep]) e

@[implemented_by evalNodeStepImpl]
private def evalNodeStep (_e : Expr) : MetaM (Except String Search.NodeStep) :=
  return .error "not evaluated"

private unsafe def evalClosingImpl (e : Expr) :
    MetaM (Except String (Option Search.LeafPlanData)) := do
  evalExpr (Except String (Option Search.LeafPlanData))
    (← mkAppM ``Except #[mkConst ``String, ← mkAppM ``Option #[mkConst ``Search.LeafPlanData]]) e

@[implemented_by evalClosingImpl]
private def evalClosing (_e : Expr) : MetaM (Except String (Option Search.LeafPlanData)) :=
  return .error "not evaluated"

private unsafe def evalLeafPlanImpl (e : Expr) : MetaM (Except String Search.LeafPlanData) := do
  evalExpr (Except String Search.LeafPlanData)
    (← mkAppM ``Except #[mkConst ``String, mkConst ``Search.LeafPlanData]) e

@[implemented_by evalLeafPlanImpl]
private def evalLeafPlan (_e : Expr) : MetaM (Except String Search.LeafPlanData) :=
  return .error "not evaluated"

private unsafe def evalOutlineImpl (e : Expr) : MetaM (Option Search.OutlineD) := do
  evalExpr (Option Search.OutlineD) (← mkAppM ``Option #[mkConst ``Search.OutlineD]) e

@[implemented_by evalOutlineImpl]
private def evalOutline (_e : Expr) : MetaM (Option Search.OutlineD) :=
  return none

private unsafe def evalReportImpl (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

@[implemented_by evalReportImpl]
private def evalReport (_e : Expr) : MetaM String :=
  return ""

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
    replaceMainGoal (CaseOutcome.goals (← applyReductionCore g sig registry dt ctx htr hfu
      refsExpr rExpr))

/-- Close the current interactive leaf if the search judges it closed: as a plan of one leaf,
hinted by the search (`Search.leafPlanData` of `close contra`), in Lean's context or by a
reflected closer. -/
def rcloseCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    match ← evalLeafPlan
        (← mkAppM ``Search.leafPlanData #[registry, refsExpr, ← searchCriteria, ctx,
          ← mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)], toExpr false]) with
    | .ok d => discard <| closeWithLeafPlan "rclose" g sig registry dt ctx htr hfu refsExpr d
    | .error _ =>
        throwError "rclose: no closer of the search closes the current context{indentExpr ctx}\n\
          (`grind_leaf` tries Lean's automation on it)"
    replaceMainGoal []

/-- **A plan by hand, with its leaves as goals**: enter the goal over non-redundant traces as
`certify` does, reflect it into its seed, give the plan (`planStx?`; none: the plan of one leaf,
`.close .contra`) an explicit leaf for every case (`Search.leafPlanData` with open leaves: a leaf
no test of the search closes is a leaf in Lean's context too), close the goal by it
(`leafPlanProof`), and return the goals of its leaves in Lean's context, which the caller closes
or hands on.  The leaf goals have `hnonredundant` in scope. -/
def handPlanCore (tactic : String) (refsStx? : Option Syntax) (planStx? : Option Syntax) :
    TacticM (Array LeafGoal) := do
  let g ← getMainGoal
  let plan? ← planStx?.mapM (Lean.Elab.Tactic.elabTerm · none)
  let (fvars, hAnd, g2) ← enterPropertyGoal tactic g
  g2.withContext do
    let obsPats ← match plan? with
      | some plan => collectObsPatterns plan
      | none => pure #[]
    let s ← reflectSeed tactic g2 fvars hAnd obsPats
    let some (R, hn) ← nonRedundantHyp? fvars
      | throwError "{tactic}: no `NonRedundant` hypothesis in scope"
    let planExpr ← match plan? with
      | some plan => instantiateMVars plan
      | none => mkAppOptM ``Plan.close #[some s.sig, some (mkConst ``Closer.contra)]
    let refsExpr ← elabRefs s.registry refsStx?
    let data ← match ← evalLeafPlan (← mkAppM ``Search.leafPlanData
        #[s.registry, refsExpr, ← criteriaData R, s.seed, planExpr, toExpr true]) with
      | .ok d => pure d
      | .error e => throwError "{tactic}: {e}"
    let (proof, goals) ← leafPlanProof tactic s.sig s.registry s.dt s.seed s.htr s.hfu
      (some (R, hn)) refsExpr data (allowNative := false)
    -- by contradiction, as `certify`: the leaf goals are made outside it, so they do not capture
    -- the negated goal
    s.close fun real => pure (mkApp proof real)
    return goals

/-- Enter interactive refutation mode: reflect the goal into its seed context, over
non-redundant traces, with the hypothesis `hnonredundant`.  A seed the search judges closed is
closed in Lean's context, or by a reflected closer, at once; otherwise it is the goal.  A lemma
over every trace that the bridge does not take there is refused, as `tactic`'s goal. -/
def refuteEnterCore (refsStx? : Option Syntax) (tactic : String := "refute_enter") :
    TacticM Unit := do
  let goals ← handPlanCore tactic refsStx? none
  let cache ← Leaf.Cache.new
  let mut left : Array MVarId := #[]
  for lg in goals do
    if lg.reason.isSome then
      match ← Leaf.closeLeaf cache lg.goal (group := lg.reason == some .groupConflict) with
      | .closed => pure ()
      | .failed realized _ => left := left.push realized
    else left := left.push lg.goal
  setGoals left.toList

/-- How a plan given by hand is checked: `check` (every leaf must be one the search judges closed),
`check_open` (every leaf is closed in Lean's context, judged closed or not), `check_open_partial`
(a leaf Lean's automation does not close is handed back, realized). -/
inductive HandPlanMode where
  | check | checkOpen | checkOpenPartial
  deriving BEq

/-- `check`, `check_open` and `check_open_partial` on the plan `planStx` (`handPlanCore`): every
leaf of the plan in Lean's context is closed there (`Leaf.closeLeaf`).  `check` requires that the
search judge each leaf closed; a leaf `omega` and `grind` do not close is an error, except under
`check_open_partial`, which hands it back realized. -/
def handPlanCheckCore (mode : HandPlanMode) (tactic : String) (refsStx? : Option Syntax)
    (planStx : Syntax) : TacticM Unit := do
  let goals ← handPlanCore tactic refsStx? (some planStx)
  if mode == .check then
    if let some lg := goals.find? (·.reason.isNone) then
      throwError "{tactic}: leaf {lg.index + 1} of the {goals.size} the plan closes in Lean's \
        context is one no closer of the search closes (`check_open` closes it in Lean's \
        context, if `omega` and `grind` do)"
  let cache ← Leaf.Cache.new
  let mut left : Array MVarId := #[]
  for lg in goals do
    match ← Leaf.closeLeaf cache lg.goal
      (group := lg.reason == some .groupConflict || lg.reason.isNone) with
    | .closed => pure ()
    | .failed realized _ =>
        if mode == .checkOpenPartial then left := left.push realized
        else if lg.reason.isSome then
          throwError gapError tactic lg.index goals.size lg.reason realized
        else
          throwError Leaf.openLeafError tactic m!"leaf {lg.index + 1} of the {goals.size} of \
            the plan (`check_open_partial` leaves such a leaf to you)" realized
  setGoals left.toList

/-! ## Greedy combinators

Each asks the search, compiled, what to do at the current leaf (`Search.nodeStep`,
`Search.closingPlanData`, `Search.outlineData`) and puts only its answer into the proof: a
literal reduction, re-derived by the kernel through `checkReductionR_step`, or a literal
plan with an explicit leaf for every case, checked through `checkLeafPlan_sound`, whose leaves
hinted to Lean's context are closed there (`closeWithLeafPlan`). -/

/-- One greedy step from the live goal, leaving successor branches as goals: close the leaf if
it closes at once (directly or by the closing suffix), else take the first accepted move. -/
def chaseCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let sc ← mkSymCtx "chase" sig registry
    match ← evalNodeStep
        (← mkAppM ``Search.nodeStep #[registry, refsExpr, ← searchCriteria, ctx]) with
    | .error msg => throwError "chase: {msg}"
    | .ok (.closes d) =>
        discard <| closeWithLeafPlan "chase" g sig registry dt ctx htr hfu refsExpr d
        replaceMainGoal []
    | .ok (.move r) =>
        replaceMainGoal (CaseOutcome.goals
          (← applyReductionCore g sig registry dt ctx htr hfu refsExpr (← redE sc r)))
    | .ok (.stuck report) => throwError "chase: {report}"

/-- Run the saturation suffix and close the leaf if it reaches a contradiction. -/
def closeSuffixCore (refsStx? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    match ← evalClosing
        (← mkAppM ``Search.closingPlanData #[registry, refsExpr, ← searchCriteria, ctx]) with
    | .error msg => throwError "close_suffix: {msg}"
    | .ok (some d) =>
        discard <| closeWithLeafPlan "close_suffix" g sig registry dt ctx htr hfu refsExpr d
        replaceMainGoal []
    | .ok none =>
        let report ← evalReport
          (← mkAppM ``Search.nodeReport #[registry, refsExpr, ← searchCriteria, ctx])
        throwError "close_suffix: the saturation suffix did not reach a contradiction here; \
          {report}"

/-- Replay `refute`'s outline under `g`, returning the leaves it leaves open, each with the
headline of its dead end: a closed subtree is discharged by its plan, a step is applied through
`applyReductionCore`.  Where the plan of a closed subtree is not proved, the subtree stays open:
the search judged a leaf of the plan closed, `omega` and `grind` do not close the leaf, and no
reflected closer accepts it.  A case of a step that the search judges closed stays open in the
same way. -/
private partial def replayOutline (sc : SymCtx) (refsExpr : Expr) (g : MVarId) :
    Search.OutlineD → TacticM (List (MVarId × String))
  | .stuck why => return [(g, why)]
  | .closed d => g.withContext do
      let (sig, registry, dt, ctx) ← parseInteractiveGoal g
      let (htr, hfu) ← recoverTraceHyps
      let s ← saveState
      try
        discard <| closeWithLeafPlan "refute" g sig registry dt ctx htr hfu refsExpr d
        return []
      catch _ =>
        s.restore
        return [(g, "the search closes this subtree by a plan, and a leaf it judges closed is \
          not proved: `omega` and `grind` do not close it, and no reflected closer accepts it")]
  | .step r cases => g.withContext do
      let (sig, registry, dt, ctx) ← parseInteractiveGoal g
      let (htr, hfu) ← recoverTraceHyps
      let outcomes ← applyReductionCore g sig registry dt ctx htr hfu refsExpr (← redE sc r)
      -- the outline has a case for every case the search does not judge closed at once
      let subs := outcomes.toList.filterMap fun | .goal g => some g | _ => none
      unless subs.length == cases.length do
        throwError "refute: the search and the checker disagree on the cases of a step"
      let mut leftover : List (MVarId × String) := outcomes.toList.filterMap fun
        | .gap g => some (g, "the search judges this case closed by the syntactic closer, and \
            `omega` and `grind` do not close it")
        | _ => none
      for (sub, c) in subs.zip cases do
        leftover := leftover ++ (← replayOutline sc refsExpr sub c)
      return leftover

/-- Run the greedy driver to completion from the live goal (`Search.outline`, with fuel
`maxFuel`), leaving stuck leaves as open goals, and say why each is stuck. -/
def refuteCore (refsStx? : Option Syntax) (maxFuel : Nat := 26) : TacticM Unit := do
  let g ← getMainGoal
  let leftover ← g.withContext do
    let (sig, registry, _, ctx) ← parseInteractiveGoal g
    let refsExpr ← elabRefs registry refsStx?
    let sc ← mkSymCtx "refute" sig registry
    let some o ← evalOutline (← mkAppM ``Search.outlineData
        #[registry, refsExpr, ← searchCriteria, mkNatLit maxFuel, ctx])
      | throwError "refute: the search's outline could not be encoded"
    replayOutline sc refsExpr g o
  replaceMainGoal (leftover.map (·.1))
  unless leftover.isEmpty do
    let whys := leftover.zipIdx.map fun ((_, why), i) => s!"\n  {i + 1}. {why}"
    logInfo m!"refute: {leftover.length} leaf goal(s) remain open — finish with `realize`/`rstep`, \
      or add sources so the chase can close them:{String.join whys}"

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

/-- The constraints of the literal context as the step tactics name them: those of its
expansion (`Ctx.expand`), where a node is its loose record, as the checker reads them.  A
constraint of a node's record is an application of the record's functions to the node, whose
parts the readers below reduce through the kernel. -/
private def readConstraints (ctx : Expr) : MetaM (Array Expr) := do
  let cs ← peelList ctx
  if ← cs.anyM (fun c => return (← kernelWhnf c).isAppOf ``Constraint.node) then
    peelList (← mkAppM ``Ctx.expand #[ctx])
  else return cs

/-- Every `factInState` entry of the literal context's expansion, with its head name. -/
private def ctxFacts (ctx : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let mut out := #[]
  for c in ← readConstraints ctx do
    match_expr (← kernelWhnf c) with
    | Constraint.factInState _ F slot =>
        let F ← kernelNormalize F
        if let some n ← factHeadName F then out := out.push (n, F, ← kernelNormalize slot)
    | _ => pure ()
  return out

/-- Every observed action of the literal context's expansion, with its head name. -/
private def ctxObserved (ctx : Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let mut out := #[]
  for c in ← readConstraints ctx do
    match_expr (← whnf c) with
    | Constraint.formula _ phi =>
        match_expr (← whnf phi) with
        | NNFFormula.atom _ pol atom =>
            if (← whnf pol).isConstOf ``Bool.true then
              match_expr (← whnf atom) with
              | FormulaAtom.action _ A slot =>
                  let A ← kernelNormalize A
                  if let some n ← actionHeadName A then
                    out := out.push (n, A, ← kernelNormalize slot)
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

/-- The open premise position of the occurrence `F` at `slot` of a literal context, for a
premise the search solves by position (`Search.positional`, under the refinements `refs`): a
premise position of a node at `slot` whose premise is `F` and that no edge of the context ends at
(`Search.openPosition?`, decided by the kernel's evaluation). -/
private def openPositionE (ctx refs F slot : Expr) : MetaM (Option Expr) := do
  let positional ← kernelWhnf (← mkAppM ``Search.positional #[refs, F])
  unless positional.isConstOf ``Bool.true do return none
  let pos ← kernelNormalize (← mkAppM ``Search.openPosition? #[ctx, F, slot])
  match_expr pos with
  | Option.some _ l => return some l
  | _ => return none

/-- Targeted `chase`: on the context fact named `f`, `solvePremise` at its open premise position
where the search solves the premise by position (`openPositionE`); otherwise `producer`, or,
when the occurrence picked is not the frontmost one of its pattern (the one `producer` takes),
`producerAt` on it at its slot. -/
def chaseNamedCore (fStx : Ident) (idx? : Option Nat) (refsStx? : Option Syntax) :
    TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let facts ← ctxFacts ctx
    let (F, slot) ← pickMatch "chase" fStx.getId idx? facts
    let frontmost := match facts.find? (·.2.1 == F) with
      | some (_, _, slot') => slot' == slot
      | none => true
    let rExpr ← match ← openPositionE ctx refsExpr F slot with
      | some l => pure (mkAppN (mkConst ``Reduction.solvePremise) #[sig, slot, l])
      | none =>
          if frontmost then mkAppM ``Reduction.producer #[F]
          else mkAppM ``Reduction.producerAt #[F, slot]
    replaceMainGoal (CaseOutcome.goals
      (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr))

/-- Targeted `origin`: `solveAction` on the observed action named `a`, at its slot. -/
def originNamedCore (aStx : Ident) (idx? : Option Nat) (refsStx? : Option Syntax) :
    TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    let (A, slot) ← pickMatch "origin" aStx.getId idx? (← ctxObserved ctx)
    let rExpr := mkAppN (mkConst ``Reduction.solveAction) #[sig, slot, A]
    replaceMainGoal (CaseOutcome.goals
      (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr))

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
    replaceMainGoal (CaseOutcome.goals
      (← applyReductionCore g sig registry dt ctx htr hfu refsExpr rExpr))

/-! ## `certify` — synthesize in the elaborator, verify in the kernel

Running the search *in the kernel* would evaluate every candidate reduction it
considers (≈13× the checker work of the plan it finally emits) as allocated
terms — minutes, then memory.  Handing it to `native_decide` instead would put the
search inside the trusted evaluation, and the compiler's axiom into the proof.

`certify` does neither, and nor does `certify_leaf`, which is `certify` on the current
leaf.  The search runs compiled **during elaboration**, where
computation leaves no trace in the proof term, and hands over only its result: the plan, with an
explicit leaf for every case and a hint at each (`Search.leafPlanData`), and the leaves it hints
to Lean's context, encoded as signature-independent data and rebuilt as literal terms
(`leafPlanE`, `constraintE`).  Each of those leaves is closed in Lean's context, a theorem the
kernel checks too, or, where Lean's automation does not close one that a closer modulo an
equational theory judged closed, hinted to that closer as a fallback (`closeWithLeafPlan`); the
kernel checks the plan with the verified `checkLeafPlan`.  Fast search, kernel-checked result, and
the axioms of an ordinary proof.  `certify_all_traces` does the same over every trace
(`checkLeafPlan_sound_all`). -/

/-! ### PROBE (every-trace-speed, not for a PR): the phases of `certifyData`, timed -/

register_option tamalean.probe.phases : Bool := {
  defValue := false
  descr := "PROBE: time the phases of certifyData (the search, each open leaf's dead end, the \
    report) before running it"
}

section ProbePhases
variable {Sig : GProtocolSignature}

/-- The number of nodes of a context. -/
def probeNodes (ctx : Ctx Sig) : Nat :=
  ctx.foldl (fun n c => if c.isNode then n + 1 else n) 0

/-- PROBE: `SolvedForm.scheduleBack`, mirrored with a counter of the classes it assembles and of
the runs it abandons. -/
partial def probeBack (env : SolvedForm.Env Sig) (edges : List (Nat × Nat)) (required : List Nat)
    (cnt : IO.Ref (Nat × Nat)) :
    Nat → List (SolvedForm.Group Sig) → SolvedForm.BuildState env →
      IO (Option (SolvedForm.BuildState env))
  | _, [], st => return if st.1.placesAll required then some st else none
  | 0, _ :: _, _ => return none
  | fuel + 1, left, st => do
      for g in SolvedForm.nextClasses env edges st.1 left do
        cnt.modify fun (a, f) => (a + 1, f)
        match (SolvedForm.assemble env edges g).run st with
        | .ok ((), st') =>
            if st'.1.keeps required g then
              match ← probeBack env edges required cnt fuel (left.filter (·.rep != g.rep)) st' with
              | some r => return some r
              | none => cnt.modify fun (a, f) => (a, f + 1)
            else cnt.modify fun (a, f) => (a, f + 1)
        | .error _ => cnt.modify fun (a, f) => (a, f + 1)
      return none

/-- PROBE: the layout of the solved check's last condition (`constructPlaced`) on a leaf, with
the number of classes, of classes it must place, of assemblies, and of abandoned runs. -/
def probeLayout (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : SolvedForm.Certificate Sig) : IO String := do
  let read := Search.readCtx ctx
  let cert := cert.withNodes ctx
  let required := SolvedForm.requiredReps ctx
  let ctx' := SolvedForm.instanceEquations registry read cert ++ read
  let tv := SolvedForm.valuation registry ctx'
  match SolvedForm.groups registry ctx' cert tv with
  | .error e => return s!"groups: {e}"
  | .ok gs =>
      let edges := SolvedForm.classEdges ctx'
      let sorted := SolvedForm.preferred gs (SolvedForm.defaultPrefer ctx' cert)
      let env := SolvedForm.Env.of registry D cert tv gs
      let start : SolvedForm.BuildState env := ⟨{}, SolvedForm.Built.Sound.empty⟩
      let cnt ← IO.mkRef (0, 0)
      let t0 ← IO.monoNanosNow
      let r ← probeBack env edges required cnt (sorted.length + 1) sorted start
      let t1 ← IO.monoNanosNow
      let (a, f) ← cnt.get
      return s!"{gs.length} classes, {required.eraseDups.length} to place; {a} assemblies, \
        {f} runs abandoned, {if r.isSome then "placed" else "not placed"}, {(t1 - t0) / 1000000} ms"

/-- PROBE: the phases of `Search.certifyData`, each timed with its result forced: the search
(`synthPlanE`), and, where it fails, for each open leaf the parts of its dead end
(`leafDeadEnd`): the certificate from its path, the solved check's conditions before the
assembly, the assembly with backtracking (`constructPlaced`), the goal table; then the report
(`pickFailure` and its rendering).  One line per measurement. -/
def probePhases (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig) :
    IO String := do
  let sink ← IO.mkRef (0 : Nat)
  let out ← IO.mkRef (#[] : Array String)
  let t0 ← IO.monoNanosNow
  -- the result depends on the clock, so it is computed after it
  let res := Search.synthPlanE registry refs D (if t0 == 0 then fuel + 1 else fuel) ctx
  let n := match res with
    | .ok p => Search.planSize p
    | .error ls => ls.length
  sink.set n
  let t1 ← IO.monoNanosNow
  let ms := fun (a b : Nat) => (b - a) / 1000000
  match res with
  | .ok p =>
      out.modify (·.push s!"search: {ms t0 t1} ms, plan of {Search.planSize p} nodes")
  | .error leaves =>
      out.modify (·.push s!"search: {ms t0 t1} ms, {leaves.length} open leaves")
      let seeded := ReusableLemma.seededFormulas lemmas ctx
      let mut tot := (0, 0, 0, 0)
      for (l, i) in leaves.zipIdx do
        let a0 ← IO.monoNanosNow
        let cert := SolvedForm.certificate registry refs (if a0 == 0 then { l with fuelOut := !l.fuelOut } else l)
        let ok := match cert with | .ok _ => 1 | .error _ => 0
        sink.set ok
        let a1 ← IO.monoNanosNow
        let ready := match cert with
          | .ok c => SolvedForm.readyForAssembly registry D (if a1 == 0 then [] else l.ctx) c
          | .error _ => false
        sink.set (if ready then 1 else 0)
        let a2 ← IO.monoNanosNow
        let full := SolvedForm.leafFailure registry refs D seeded (if a2 == 0 then { l with fuelOut := !l.fuelOut } else l)
        let kind := match full with
          | .ok none => "solved"
          | .ok (some _) => "fails"
          | .error _ => "unreplayed"
        sink.set kind.length
        let a3 ← IO.monoNanosNow
        let v := Search.leafDeadEnd registry refs D seeded true (if a3 == 0 then { l with fuelOut := !l.fuelOut } else l)
        sink.set v.deadEnd.priority
        let a4 ← IO.monoNanosNow
        tot := (tot.1 + (a1 - a0), tot.2.1 + (a2 - a1), tot.2.2.1 + (a3 - a2), tot.2.2.2 + (a4 - a3))
        if ready then
          if let .ok c := cert then
            let lay ← probeLayout registry D l.ctx c
            let pref := match SolvedForm.constructPlaced registry D l.ctx c (backtrack := false) with
              | .ok _ => "the order of preference places every class"
              | .error why => s!"the order of preference fails: {why}"
            out.modify (·.push s!"  leaf {i} layout: {lay}; {pref}")
            -- the leaf drawn, where the order of preference fails
            if (SolvedForm.constructPlaced registry D l.ctx c (backtrack := false)).toOption.isNone then
              let (pr, _) := Search.leafPrinters registry l.ctx
              out.modify (·.push (Graph.renderText
                (Graph.buildGraphWith pr (Search.displayCtx registry l.ctx))))
        out.modify (·.push s!"  leaf {i}: path {l.path.length}, ctx {l.ctx.length} constraints, \
          {probeNodes l.ctx} nodes, fuelOut {l.fuelOut}, unexplored {l.unexplored}; \
          certificate {ms a0 a1} ms, ready {ready} {ms a1 a2} ms, solved check ({kind}) \
          {ms a2 a3} ms, dead end (priority {v.deadEnd.priority}) {ms a3 a4} ms")
      out.modify (·.push s!"leaves total: certificate {tot.1 / 1000000} ms, conditions before \
        the assembly {tot.2.1 / 1000000} ms, solved check {tot.2.2.1 / 1000000} ms, dead end \
        {tot.2.2.2 / 1000000} ms")
      let b0 ← IO.monoNanosNow
      let f := Search.pickFailure registry refs D seeded (if b0 == 0 then [] else leaves)
      let txt := match f with
        | some f => f.render registry D (some (fuel, "")) []
        | none => ""
      sink.set txt.length
      let b1 ← IO.monoNanosNow
      out.modify (·.push s!"report (pickFailure and render): {ms b0 b1} ms")
      -- the context sizes along the reported leaf's path
      if let some f := f then
        let sizes := f.path.map fun st => s!"{st.ctx.length}/{probeNodes st.ctx}"
        out.modify (·.push s!"reported leaf: path {f.path.length}; ctx size/nodes along it: \
          {String.intercalate " " sizes} → {f.leaf.length}/{probeNodes f.leaf}")
  return String.intercalate "\n" (← out.get).toList

/-- PROBE: counters of the search mirror (`probeGo`). -/
structure ProbeStats where
  steps : Nat := 0
  ctxSum : Nat := 0
  ctxMax : Nat := 0
  nodeSum : Nat := 0
  movesSum : Nat := 0
  closed : Nat := 0
  suffixClosed : Nat := 0
  stuck : Nat := 0
  fuelOut : Nat := 0
  tCloser : Nat := 0
  tSuffix : Nat := 0
  tMoves : Nat := 0
  tMemo : Nat := 0
  tDrop : Nat := 0
  /-- the moves taken, by reduction kind, with the cases they had -/
  kinds : List (String × Nat × Nat) := []

def ProbeStats.addKind (s : ProbeStats) (k : String) (n : Nat) : ProbeStats :=
  match s.kinds.find? (·.1 == k) with
  | some _ =>
      { s with kinds := s.kinds.map fun (k', c, m) =>
                 if k' == k then (k', c + 1, m + n) else (k', c, m) }
  | none => { s with kinds := (k, 1, n) :: s.kinds }

/-- PROBE: `Search.goGreedyBudget`, mirrored step for step in `IO`, with counters and the time of
each part of a step: the leaf closers, the closing suffix, the ranked moves, the bookkeeping, the
minimisation.  It takes the same moves (`searchStep`'s order), with the same fuel and budget. -/
partial def probeGo (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (st : IO.Ref ProbeStats) (budget : Option Nat) (fuel : Nat)
    (next : Supply) (ctx : Ctx Sig) (memo : Search.Memo Sig) :
    IO (Option (Plan Sig) × Option Nat) := do
  let sink ← IO.mkRef (0 : Nat)
  st.modify fun s =>
    { s with steps := s.steps + 1, ctxSum := s.ctxSum + ctx.length,
             ctxMax := max s.ctxMax ctx.length, nodeSum := s.nodeSum + probeNodes ctx }
  let a0 ← IO.monoNanosNow
  let closes := Search.leafCloses registry (if a0 == 0 then [] else ctx) || Search.patternCloses D ctx
  sink.set (if closes then 1 else 0)
  let a1 ← IO.monoNanosNow
  st.modify fun s => { s with tCloser := s.tCloser + (a1 - a0) }
  if closes then
    st.modify fun s => { s with closed := s.closed + 1 }
    return (some (.close .contra), budget)
  let suffix := Search.tryCloseSuffixMin registry refs D next (if a1 == 0 then [] else ctx)
  sink.set (if suffix.isSome then 1 else 0)
  let a2 ← IO.monoNanosNow
  st.modify fun s => { s with tSuffix := s.tSuffix + (a2 - a1) }
  if let some p := suffix then
    st.modify fun s => { s with suffixClosed := s.suffixClosed + 1 }
    return (some p, budget)
  let moves := Search.acceptedMoves registry refs D (if a2 == 0 then [] else ctx) memo next
  sink.set moves.length
  let a3 ← IO.monoNanosNow
  st.modify fun s =>
    { s with tMoves := s.tMoves + (a3 - a2), movesSum := s.movesSum + moves.length }
  match moves with
  | [] =>
      st.modify fun s => { s with stuck := s.stuck + 1 }
      return (none, budget.map (· - 1))
  | (r, cases) :: _ =>
      match Search.fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          st.modify fun s => { s with fuelOut := s.fuelOut + 1 }
          return (none, budget.map (· - 1))
      | some fuel' =>
          st.modify fun s => s.addKind (Search.reductionTag r) cases.length
          let inner := if budget.isNone && Search.rawMove registry refs ctx next r then
              some Search.rawLeafBound else budget
          let b0 ← IO.monoNanosNow
          let memo' := Search.Memo.step registry refs (if b0 == 0 then [] else ctx) memo r next
          let anns := SolvedForm.caseExplanations registry refs next ctx r
          sink.set (memo'.freeRun + anns.length)
          let b1 ← IO.monoNanosNow
          st.modify fun s => { s with tMemo := s.tMemo + (b1 - b0) }
          let mut b := inner
          let mut subs : Array (Option (Plan Sig)) := #[]
          let mut anns := anns
          for c in cases do
            let (p, b') ← probeGo registry refs D st b (Search.caseFuel b fuel') c.1 c.2
              (memo'.withCase anns.head?.join)
            anns := anns.tail
            b := b'
            subs := subs.push p
          let ok := subs.all (·.isSome)
          let res ← if ok then do
              let c0 ← IO.monoNanosNow
              let plan := Search.dropStep registry refs D next (if c0 == 0 then [] else ctx)
                (.reduce r (subs.toList.filterMap id))
              sink.set (Search.planSize plan)
              let c1 ← IO.monoNanosNow
              st.modify fun s => { s with tDrop := s.tDrop + (c1 - c0) }
              pure (some plan)
            else pure none
          return (res, if budget.isNone then none else b)

/-- PROBE: the mirror of the search from the goal (`synthPlanE`), with its counters. -/
def probeSearch (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : IO String := do
  let st ← IO.mkRef ({} : ProbeStats)
  let t0 ← IO.monoNanosNow
  let (p, _) ← probeGo registry refs D st none fuel (Supply.ofCtx ctx) ctx {}
  let t1 ← IO.monoNanosNow
  let s ← st.get
  let ms := fun (n : Nat) => n / 1000000
  let kinds := (s.kinds.toArray.qsort (fun a b => a.2.1 > b.2.1)).toList.map fun (k, c, n) =>
    s!"{k} {c}×(cases {n})"
  return s!"mirror: {ms (t1 - t0)} ms, {if p.isSome then "closed" else "failed"}; \
    {s.steps} search steps (closed at once {s.closed}, by the suffix {s.suffixClosed}, stuck \
    {s.stuck}, out of fuel {s.fuelOut}); mean context {s.ctxSum / max s.steps 1} constraints \
    (max {s.ctxMax}), mean nodes {s.nodeSum / max s.steps 1}; mean ranked moves \
    {(s.movesSum * 10 / max s.steps 1)}/10 per step\n  time: closers {ms s.tCloser} ms, \
    suffix {ms s.tSuffix} ms, ranked moves {ms s.tMoves} ms, bookkeeping {ms s.tMemo} ms, \
    minimisation {ms s.tDrop} ms\n  moves taken: {String.intercalate ", " kinds}"

end ProbePhases

/-! ### PROBE (every-trace-speed, not for a PR): a report that searches the orders of the
classes only where it must

The report of a failed search (`Search.pickFailure`) runs the solved check on every open leaf,
and the check's last condition, the assembly of a trace (`SolvedForm.constructPlaced`), backtracks
over the orders of the leaf's classes (`scheduleBack`).  On a leaf where the order of preference
does not place every class that search can take 10⁵–10⁶ assemblies.  Here the report first runs
the check with the assembly in the order of preference only: where that places every class the
leaf is solved, as the full check says (the backtracking search tries that order first); where
the check fails before the assembly, its verdict is the full check's.  Only a leaf in between is
undecided.  The reported leaf is the first of the highest rank, as before: an undecided leaf that
comes before the first leaf known to be solved is decided by the full check, in order, until one
is solved; with no leaf known to be solved, every undecided leaf is.  So the reported leaf and its
report are the same, and so is every other leaf's headline but those of the undecided leaves
after the reported one, which say that they are undecided. -/

register_option tamalean.probe.cheapReport : Bool := {
  defValue := false
  descr := "PROBE: the failure report searches the orders of a leaf's classes only where the \
    reported leaf depends on it"
}

section CheapReport
variable {Sig : GProtocolSignature}

/-- `SolvedForm.firstFailure` with the assembly in the order of preference only. -/
def firstFailureNoBack (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (lemmas : List (NNFFormula Sig)) (ctx : Ctx Sig) (cert : SolvedForm.Certificate Sig)
    (next : Supply := Supply.ofCtx ctx) : Option (SolvedForm.Failure Sig) :=
  let cert₀ := cert
  let cert := cert.withNodes ctx
  let raw := ctx
  let ctx := Search.readCtx ctx
  let v := SolvedForm.View.of registry ctx cert
  SolvedForm.firstOf
    [fun _ => SolvedForm.equationFailure registry v ctx,
     fun _ => SolvedForm.classFailure registry v,
     fun _ => SolvedForm.layoutFailure v ctx,
     fun _ => SolvedForm.instanceFailure v ctx cert,
     fun _ => SolvedForm.supplyFailure registry v ctx raw,
     fun _ => SolvedForm.actionFailure registry v ctx,
     fun _ => SolvedForm.explainedFailure registry D v ctx cert,
     fun _ => SolvedForm.formulaFailure registry lemmas ctx next,
     fun _ =>
       let r := Search.Resolved.of registry ctx
       SolvedForm.firstOf
         [fun _ => SolvedForm.pairingFailure registry D ctx r,
          fun _ => SolvedForm.mergeFailure registry D v ctx r,
          fun _ => SolvedForm.orderFailure registry D v ctx r],
     fun _ => match SolvedForm.constructPlaced registry D raw cert₀ (backtrack := false) with
       | .ok _ => none
       | .error why => some (.assembly why)]

/-- **What the cheap check says of a leaf**: its failure as the full check gives it (`.ok`), or
undecided (`.error`), where it passes every condition before the assembly and the assembly in
the order of preference does not place every class. -/
def cheapLeafFailure (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (l : Search.OpenLeaf Sig) :
    Except String (Except Unit (Option (SolvedForm.Failure Sig))) :=
  (SolvedForm.certificate registry refs l).map fun cert =>
    match firstFailureNoBack registry D lemmas l.ctx cert l.next with
    | none => .ok none
    -- every condition before the assembly holds (it is the last), and the order of preference
    -- does not place every class: another order may
    | some (.assembly _) => .error ()
    | some f => .ok (some f)

/-- `Search.leafDeadEnd`, from the leaf's solved check `failure` (`SolvedForm.leafFailure`). -/
def leafDeadEndFrom (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (recorded : Bool) (l : Search.OpenLeaf Sig)
    (failure : Except String (Option (SolvedForm.Failure Sig))) : Search.Verdict Sig :=
  match failure with
  | .error why =>
      { deadEnd := .unreplayed why, goals := Search.openGoals registry refs D l.ctx l.memo l.next }
  | .ok none =>
      { deadEnd := .solved, goals := Search.openGoals registry refs D l.ctx l.memo l.next }
  | .ok (some f) =>
      let move := if l.fuelOut || l.unexplored then
          (Search.acceptedMoves registry refs D l.ctx l.memo l.next).head?
        else none
      match move with
      | some (r, _) =>
          { deadEnd := if l.unexplored then .unexplored (some r) l.fuelOut else .fuel (some r),
            unsolved := some f }
      | none =>
          let goals := Search.openGoals registry refs D l.ctx l.memo l.next
          if !recorded then
            match Search.blockedGoal goals with
            | some (g, b) => { deadEnd := .withheld g b, goals }
            | none => { deadEnd := .unchecked, goals }
          else
            let deadEnd := match f with
              | .goal (.attacker (.inexact F s case)) =>
                  Search.DeadEnd.withheld (.premise F s) (.inexact (Search.sourceOf refs F) case)
              | f =>
                  match (Search.answers l.ctx f).find? (Search.acceptsMove registry refs D l.next l.ctx) with
                  | some r =>
                      match Search.gateOf goals r with
                      | some (g, b) => .withheld g b
                      | none => .notProposed r
                  | none => .stuck
            { deadEnd, unsolved := some f, goals }

/-- The headline of a leaf the cheap report leaves undecided. -/
def undecidedHeadline : String :=
  "undecided: the leaf passes every condition of the solved check before the assembly, and the \
    assembly in the order of preference leaves a class without a time point; the report searches \
    the other orders only where the reported leaf depends on them"

/-- **`Search.pickFailure`, with the cheap check first**: the same reported leaf and report, the
same headlines but for the undecided leaves after the reported one. -/
def pickFailureCheap (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (leaves : List (Search.OpenLeaf Sig)) :
    Option (Search.Failure Sig) :=
  let cheap := leaves.map fun l => (l, cheapLeafFailure registry refs D lemmas l)
  -- the verdict of each leaf the cheap check decides
  let decided : List (Option (Search.Verdict Sig)) := cheap.map fun (l, c) =>
    match c with
    | .error why => some (leafDeadEndFrom registry refs D true l (.error why))
    | .ok (.ok f) => some (leafDeadEndFrom registry refs D true l (.ok f))
    | .ok (.error ()) => none
  -- the undecided leaves before the first solved one, decided by the full check in order, until
  -- one is solved (with no solved leaf, every undecided leaf)
  let (verdicts, _) := (leaves.zip decided).foldl
    (fun (acc : Array (Option (Search.Verdict Sig)) × Bool) (l, v?) =>
      let (vs, found) := acc
      match v? with
      | some v => (vs.push (some v), found || v.deadEnd matches .solved)
      | none =>
          if found then (vs.push none, found)
          else
            let v := Search.leafDeadEnd registry refs D lemmas true l
            (vs.push (some v), v.deadEnd matches .solved))
    (#[], false)
  let judged := (leaves.zip verdicts.toList).zipIdx.filterMap fun ((l, v?), i) =>
    v?.map fun v => (l, v, i)
  (Search.firstBest (fun x => x.2.1.deadEnd.priority) judged).map fun (l, v, i) =>
    { deadEnd := v.deadEnd, unsolved := v.unsolved, leaf := l.ctx, memo := l.memo
      path := l.path, others := v.goals
      rest := ((leaves.zip verdicts.toList).zipIdx.filter (·.2 != i)).map fun ((l', v'?), _) =>
        match v'? with
        | some v' => v'.deadEnd.headline registry D l'.ctx v'.unsolved v'.goals
        | none => undecidedHeadline }

/-- **`Search.certifyData` with the cheap report** (`pickFailureCheap`); over every trace no trace
is asked for (`want` is `none`), and a plan is as before. -/
def certifyDataCheap (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Search.Wanted Sig)) (probablyFalse : List String) :
    Search.CertifyD :=
  match want with
  | some _ => Search.certifyData registry refs D lemmas fuel ctx raise want probablyFalse
  | none =>
  match Search.synthPlanE registry refs D fuel ctx with
  | .ok plan =>
      match Search.leafPlanData registry refs D ctx plan with
      | .ok d => .plan d
      | .error e => .failure s!"the synthesized plan: {e}"
  | .error leaves =>
      match pickFailureCheap registry refs D (ReusableLemma.seededFormulas lemmas ctx) leaves with
      | some f =>
          let solved := match f.deadEnd with
            | .solved | .stuck => probablyFalse
            | _ => []
          .failure (f.render registry D (some (fuel, raise)) solved)
      | none => .failure "the search failed without an open leaf"

end CheapReport

/-! ### PROBE (every-trace-speed, not for a PR): the budget of open leaves below a table case

Below an attacker move by the rules or a chain (`Search.rawMove`) the search's cases share a
budget of `rawLeafBound` open leaves, past which it explores a case by the steps that cost no
fuel only.  A `solveAction` on a `KU` that a table or a graph source answers is no such move, so
a failing search below it runs every branch to the end of its fuel.  This variant opens the
budget below such a move too.  A search that succeeds leaves no open leaf and spends no budget,
so every plan is the one the search finds without it; only a failing search explores less. -/

register_option tamalean.probe.tableBudget : Bool := {
  defValue := false
  descr := "PROBE: below a solveAction on a KU the search's cases share the budget of open \
    leaves of a raw attacker move"
}

/-- A move that opens the budget: `Search.rawMove`, or `solveAction` on a `KU`. -/
def budgetMove (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (next : Supply) (r : Reduction Sig) : Bool :=
  Search.rawMove registry refs ctx next r || match r with
    | .solveAction _ (.KU _) => true
    | _ => false

mutual
/-- `Search.goGreedyBudget`, with the budget opened at `budgetMove`. -/
partial def goBudgetV (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (budget : Option Nat) (fuel : Nat) (next : Supply) (ctx : Ctx Sig)
    (memo : Search.Memo Sig) :
    Except (List (Search.OpenLeaf Sig)) (Plan Sig) × Option Nat :=
  match Search.searchStep registry refs D next ctx memo with
  | .closes plan => (.ok plan, budget)
  | .stuck => (.error [{ next, ctx, memo, fuelOut := false }], budget.map (· - 1))
  | .move r cases =>
      match Search.fuelAfter (memo.freeStep registry ctx r) fuel with
      | none =>
          (.error [{ next, ctx, memo, fuelOut := true, unexplored := budget == some 0 }],
            budget.map (· - 1))
      | some fuel' =>
          let inner := if budget.isNone && budgetMove registry refs ctx next r then
              some Search.rawLeafBound else budget
          let res := goCasesV registry refs D inner fuel'
            (Search.Memo.step registry refs ctx memo r next)
            (SolvedForm.caseExplanations registry refs next ctx r) cases
          (Search.stepResult registry refs D next ctx r cases.length res.1,
            if budget.isNone then none else res.2)

/-- `Search.goGreedyCases`, for `goBudgetV`. -/
partial def goCasesV (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (budget : Option Nat) (fuel : Nat) (memo : Search.Memo Sig)
    (anns : List (Option (SolvedForm.Explanation Sig))) :
    List (Supply × Ctx Sig) →
      List (Except (List (Search.OpenLeaf Sig)) (Plan Sig)) × Option Nat
  | [] => ([], budget)
  | c :: cs =>
      let res := goBudgetV registry refs D budget (Search.caseFuel budget fuel) c.1 c.2
        (memo.withCase anns.head?.join)
      let rest := goCasesV registry refs D res.2 fuel memo anns.tail cs
      (res.1 :: rest.1, rest.2)
end

/-- **`Search.certifyData` with the budget below a table case** (`goBudgetV`), and the report of
`certifyDataCheap` where `cheap`. -/
def certifyDataBudget (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Search.Wanted Sig)) (probablyFalse : List String)
    (cheap : Bool) : Search.CertifyD :=
  match want with
  | some _ => Search.certifyData registry refs D lemmas fuel ctx raise want probablyFalse
  | none =>
  match (goBudgetV registry refs D none fuel (Supply.ofCtx ctx) ctx {}).1 with
  | .ok plan =>
      match Search.leafPlanData registry refs D ctx plan with
      | .ok d => .plan d
      | .error e => .failure s!"the synthesized plan: {e}"
  | .error leaves =>
      let seeded := ReusableLemma.seededFormulas lemmas ctx
      let f? := if cheap then pickFailureCheap registry refs D seeded leaves
        else Search.pickFailure registry refs D seeded leaves
      match f? with
      | some f =>
          let solved := match f.deadEnd with
            | .solved | .stuck => probablyFalse
            | _ => []
          .failure (f.render registry D (some (fuel, raise)) solved)
      | none => .failure "the search failed without an open leaf"


private unsafe def evalProbePhasesImpl (e : Expr) : MetaM String := do
  let act ← evalExpr (IO String) (mkApp (mkConst ``IO) (mkConst ``String)) e
  act

@[implemented_by evalProbePhasesImpl]
private def evalProbePhases (_e : Expr) : MetaM String :=
  return "not evaluated"

private unsafe def evalCertifyImpl (e : Expr) : MetaM Search.CertifyD :=
  evalExpr Search.CertifyD (mkConst ``Search.CertifyD) e

@[implemented_by evalCertifyImpl]
private def evalCertify (_e : Expr) : MetaM Search.CertifyD :=
  return .failure "not evaluated"

/-- A witness the search returns, rebuilt as a literal term. -/
private def witnessE (sc : SymCtx) (w : Search.WitnessD) : MetaM Expr := do
  let termTy := mkApp (mkConst ``GTerm) sc.tsig
  let steps ← w.mapM fun (rule, vals) => do
    return mkAppN (mkConst ``Witness.StepD.mk) #[sc.sig, natE rule, listE termTy (← vals.mapM (termE sc))]
  return listE (mkApp (mkConst ``Witness.StepD) sc.sig) steps

/-- What a trace built from a leaf must be (`Search.Wanted`), as a term: the formula it must
satisfy, whether it must pass the built-in redundancy criteria, and what it is called; `none`
when the search is asked for no trace. -/
private def wantedE (sig : Expr) (want? : Option (Expr × Bool × String)) : MetaM Expr := do
  match want? with
  | none => mkAppOptM ``Option.none #[some (mkApp (mkConst ``Search.Wanted) sig)]
  | some (ψ, builtinCriteria, noun) =>
      mkAppM ``Option.some
        #[mkAppN (mkConst ``Search.Wanted.mk) #[sig, ψ, toExpr builtinCriteria, mkStrLit noun]]

/-- **What the statement an attack refutes is over**: what the kernel checks of the trace before
the attack is reported (`Search.Wanted.accepts`), and what the report concludes. -/
inductive AttackOver where
  /-- Every trace (a lemma over every trace, entered through the bridge): the witness check, and
  the lemma is false. -/
  | everyTrace
  /-- The traces the built-in criteria keep, which `Witness.nonRedundantB` decides: the witness
  check and that check, and the lemma is false over them (`Witness.not_holdsNonRedundant_of_check`,
  the strong form). -/
  | builtinCriteria
  /-- The traces other criteria keep, which `Witness.nonRedundantB` does not decide (`why`), the
  lemma's formula bridgeable: the witness check alone, and the lemma is false over them by the
  bridge (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`, the general form). -/
  | bridge (why : String)

/-- The Boolean the kernel evaluates on a trace before the attack is reported includes
`Witness.nonRedundantB`. -/
private def AttackOver.builtinCriteria? : AttackOver → Bool
  | .builtinCriteria => true
  | _ => false

/-- A trace the search returns, rebuilt as a literal term for the kernel to check; `tacticName`
names the tactic in errors. -/
def witnessLiteral (tacticName : String) (sig registry : Expr) (w : Search.WitnessD) :
    MetaM Expr := do
  witnessE (← mkSymCtx tacticName sig registry) w

/-- A realization the construction returns, rebuilt as a literal term (`Witness.Realization`). -/
def realizationLiteral (tacticName : String) (sig registry : Expr) (r : Search.RealizationD) :
    MetaM Expr := do
  let sc ← mkSymCtx tacticName sig registry
  let termTy := mkApp (mkConst ``GTerm) sc.tsig
  let termId := mkConst ``TermMetaId
  let timeId := mkConst ``TimeMetaId
  let nat := mkConst ``Nat
  let prod := fun (α β : Expr) => mkAppN (mkConst ``Prod [Level.zero, Level.zero]) #[α, β]
  let pair := fun (α β a b : Expr) =>
    mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[α, β, a, b]
  let terms ← r.terms.mapM fun (m, t) => do return pair termId termTy (termIdE m) (← termE sc t)
  let times := r.times.map fun (s, k) => pair timeId nat (timeE s) (natE k)
  let natPair := prod nat nat
  let providers := r.providers.map fun ((j, l), (i, k)) =>
    pair natPair natPair (pair nat nat (natE j) (natE l)) (pair nat nat (natE i) (natE k))
  return mkAppN (mkConst ``Witness.Realization.mk)
    #[sig, listE (prod termId termTy) terms, listE (prod timeId nat) times,
      listE (prod natPair natPair) providers]

/-- The witness check of the trace `w` against `ψ`, as a term (`Witness.check`). -/
private def witnessCheckE (sig registry ψ w : Expr) : Expr :=
  mkAppN (mkConst ``Witness.check) #[sig, registry, ψ, w]

/-! ## The trace reported: its redundancy elimination

A trace `certify` builds from a leaf, once the Boolean the kernel evaluates on a reported trace
is true on it (`Search.Wanted.accepts`), is run through the redundancy elimination of the
criteria the statement is over, or of the model's for a statement over every trace
(`Search.eliminateWitness`, `Tamalean/Engine/Search/Elimination.lean`).  Where the elimination
changes nothing, the trace is reported as it is.  Where it changes the trace and that Boolean is
true on the result, the result is reported, and the kernel checks it in the trace's place.  Where
the Boolean is false on the result, the trace is reported as it is, with a note: over criteria
other than the built-in ones, that the trace is redundant under them and that eliminating its
redundancy removes the violation (for a formula that mentions `KU`), or why the result is
rejected.  Over the built-in criteria, which the kernel's check decides, the trace is kept by
them and has no note.  The elimination is the proof library's, passed by name, and runs
interpreted. -/

/-- The redundancy elimination of an encoded witness (`Search.eliminateWitness`), compiled. -/
abbrev EliminateFn := Search.WitnessD → Search.EliminationD

private unsafe def evalEliminateImpl (e : Expr) : MetaM EliminateFn :=
  evalExpr EliminateFn (mkConst ``EliminateFn) e

@[implemented_by evalEliminateImpl]
private def evalEliminate (_e : Expr) : MetaM EliminateFn := return fun _ => .unchanged

/-- **The redundancy elimination of a trace `certify` built** (`w`), under the criteria `R`,
with what the kernel evaluates on a reported trace: the witness check against `ψ`, and
`Witness.nonRedundantB` with the data `D` where `builtin` (`Search.Wanted.accepts`); `noun` names
the trace.  Whatever goes wrong in building or running it leaves `w` as it is. -/
private def eliminatedTrace (sig registry R D ψ : Expr) (builtin : Bool) (noun : String)
    (w : Search.WitnessD) : MetaM Search.EliminationD := do
  try
    -- the trace's type and the elimination are the proof library's, named by their literals
    let gstep := mkApp (mkConst `Tamalean.Core.GStep) sig
    let toTrace ← mkAppOptM `Tamalean.Core.Witness.traceOfD #[some sig, some registry]
    let elim ← mkAppM `Tamalean.Core.RedundancyCriteria.eliminate #[R]
    let rule ← mkAppOptM `Tamalean.Core.GStep.lawfulRule #[some sig]
    let val ← mkAppOptM `Tamalean.Core.GStep.valuation #[some sig]
    let want := mkAppN (mkConst ``Search.Wanted.mk) #[sig, ψ, toExpr builtin, mkStrLit noun]
    let f ← mkAppOptM ``Search.eliminateWitness
      #[some sig, some gstep, some registry, some D, some want, some toTrace, some elim,
        some rule, some val]
    return (← evalEliminate (← instantiateMVars f)) w
  catch _ => return .unchanged

/-- What a report says of a trace that is reported as built, its redundancy elimination under
`criteria` rejected (`Search.EliminationD.rejected`): that the trace is redundant under them, and
that eliminating its redundancy removes the violation (an attack) or the witness (the formula of
an exists-trace lemma); or, where the formula is not what fails, why the result is no `noun`. -/
private def rejectedNote (noun criteria : String) (formulaFails : Bool) (why : String) : String :=
  if formulaFails then
    let removed := if noun == "attack" then "removes the violation"
      else "removes the witness: the formula does not hold on the result"
    s!"the trace is redundant under {criteria}, and eliminating its redundancy {removed}"
  else s!"its redundancy elimination under {criteria} is no {noun}: {why}"

/-- The nodes of an encoded plan with explicit leaves, its eager splits (`Reduction.kuImplicit`) and
its merges (`Reduction.kuUnique`, `Reduction.kdUnique`). -/
private partial def leafPlanDStats : Checker.LeafPlanD → Nat × Nat × Nat
  | .leaf _ => (1, 0, 0)
  | .reduce r cases =>
      let (n, k, m) := cases.foldl
        (fun (a, b, c) p => let (x, y, z) := leafPlanDStats p; (a + x, b + y, c + z)) (0, 0, 0)
      (n + 1, k + (match r with | .kuImplicit _ _ => 1 | _ => 0),
        m + match r with | .kuUnique _ _ _ | .kdUnique _ _ _ => 1 | _ => 0)

/-- How often each closer of `cs` occurs, as text: `atomDistinctClash ×11, openContra ×4`. -/
private def closerCounts (cs : List NamedCloser) : String :=
  let names := cs.map NamedCloser.name
  ", ".intercalate (names.eraseDups.map fun n => s!"{n} ×{(names.filter (· == n)).length}")

/-- The statistics line of a plan as checked (`tamalean.certifyStats`): its nodes, its leaves
(in Lean's context, by a reflected closer, and by a reflected closer as a fallback, where Lean's
automation did not close them), its eager splits and merges, and the traces it is checked over. -/
private def leafPlanStats (tacticName over : String) (d : Search.LeafPlanData) : String :=
  let (nodes, splits, merges) := leafPlanDStats d.plan
  let (k, j, f) := (d.leaves.length, d.closers.length, d.fellBack.length)
  let n := k + j + f
  let leaves :=
    if n == 0 then "no leaf"
    else if k == n then
      s!"{Search.plural n "leaf" "leaves"}, {if n == 1 then "" else "all "}closed in \
        Lean's context"
    else
      let refl := if j == 0 then "" else s!", {j} by a reflected closer: {closerCounts d.closers}"
      let fb := if f == 0 then ""
        else s!", {f} by a reflected closer as a fallback: {closerCounts d.fellBack}"
      s!"{Search.plural n "leaf" "leaves"} ({k} closed in Lean's context{refl}{fb})"
  let wide := if d.provedWide == 0 then ""
    else s!" ({Search.plural d.provedWide "leaf" "leaves"} proved only from the constraints its \
      closing test does not need)"
  s!"{tacticName}: plan of {nodes} nodes, {leaves}{wide}, {splits} eager splits, {merges} merges, \
    checked over {over}"

/-- The census line of a plan (`tamalean.certifyStats`): its reductions by kind, most frequent
first, the `substitute` steps that follow the use of a source case or a table entry at once
(`Search.LeafAcc.tally`), and the plan nodes below a fresh name's graph source, with those below a
`freshUnique` that starts one of its cases (`Search.freshCensus`). -/
private def leafPlanCensus (tacticName : String) (d : Search.LeafPlanData) : String :=
  let kinds := (d.kinds.mergeSort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 ≤ b.1)).map
    fun (k, n) => s!"{k} {n}"
  s!"{tacticName}: census: {", ".intercalate kinds}; {d.afterSource} substitute steps right \
    after a source case or table entry; {d.freshNodes.get.1} nodes below a fresh name's source, \
    {d.freshNodes.get.2} of them below a freshUnique at its case"

/-- Close the current interactive leaf with the plan with explicit leaves `data`, through
`closeWithLeafPlan`; the plan as checked, its fallbacks taken. -/
private def closeCurrentLeafWithLeaves (tactic : String) (refsStx? : Option Syntax)
    (data : Search.LeafPlanData) (overEveryTrace : Bool := false)
    (table? : Option (Expr × Expr) := none) (graph? : Option GraphData := none) :
    TacticM Search.LeafPlanData := do
  let g ← getMainGoal
  let d ← g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    closeWithLeafPlan tactic g sig registry dt ctx htr hfu
      (← graphRefs registry refsStx? overEveryTrace graph?) data overEveryTrace table? graph?
  replaceMainGoal []
  return d

/-- The note a report that stops for want of a source gets when the search ran on the raw
sources alone (no `using`, and the registry's default sources are `[]`) and the frontend recorded
why it derived no sources for the model (`SourcesDiagnostic`); empty otherwise. -/
private def sourcesNote (registry refsExpr : Expr) (refsStx? : Option Syntax) (msg : String) :
    MetaM String := do
  unless refsStx?.isNone && msg.startsWith "no source for " do return ""
  unless (← kernelWhnf refsExpr).isAppOfArity ``List.nil 1 do return ""
  let some inst ← synthInstance? (← mkAppM ``SourcesDiagnostic #[registry]) | return ""
  match ← kernelWhnf (← mkAppOptM ``SourcesDiagnostic.why #[none, some registry, some inst]) with
  | .lit (.strVal why) =>
      return s!"no default sources: the frontend derived none for this model, since {why}\n"
  | _ => return ""

/-- Shared back half of `certify`, `certify_leaf` and `certify_all_traces`: synthesize from the
current interactive leaf, reify the result as a literal plan, and let the kernel check it.  A
failed search is reported as `tacticName`'s, suggesting `tacticName` at twice the fuel, and then
`failureHint`.

The leaf is one entered over non-redundant traces.  The search runs with the data of the criteria
of its `hnonredundant` (`searchCriteria`): it splits pairs eagerly, merges and orders as they let
it, and closes a leaf by a forbidden pattern of theirs.  Its plan comes with an explicit leaf for
every case, each hinted by the search's oracle (`Search.leafHint`), is
checked with `checkLeafPlan`, and its leaves hinted to Lean's context are closed there, or fall
back to their reflected closers (`closeWithLeafPlan`).  The statistics (`tamalean.certifyStats`)
are of the plan as checked, after its fallbacks.

With `overEveryTrace`, which `certify_all_traces` alone passes, the leaf is one entered over every
trace: the search runs with the data of no criteria and, without a `using` clause, in the
registry's `DefaultSources` alone, and the plan is checked with `checkLeafPlan` and the data of no
criteria, through `checkLeafPlan_sound_all`.

**A source table.**  Where the registry has one (`sourceTable?`: `DefaultSourceTableUnderCriteria`
over non-redundant traces, else `DefaultSourceTable`; over every trace the latter only), the
search and the kernel both get it with the data (`CriteriaData.withTable`), and the plan is
checked through `checkLeafPlan_sound_table` (`checkLeafPlan_sound_all_table`) with the table's
certificate.
No trace is built there, and when the leaf a report is about is solved, or one the search is
stuck at, the report adds the note that says so and points to `certify` (`Search.noTraceNote`).

**An attack.**  `attack?` is the negation of the lemma's formula, and what the statement is over
(`AttackOver`), when the leaf is the seed of a lemma (`certify`, not `certify_leaf`).
When the search fails, it builds a trace from each of its open leaves in turn
(`Search.certifyData`) and returns the first on which the Boolean below, compiled, is true
(`Search.Wanted.accepts`).  That trace is run through the redundancy elimination of the criteria
the leaf was entered over (`eliminatedTrace`): where the elimination changes it and the same
Boolean is true on the result, the result is the trace reported, and the report says so.  The
kernel then evaluates the same Boolean on the trace reported, rebuilt as a
literal term (`Witness.check`, and `Witness.nonRedundantB` for a statement over the traces the
built-in criteria keep, which it decides), and only a trace the kernel accepts is reported as an
attack: over other criteria the bridge takes it to the traces they keep.  The goal cannot be
proved either way: the report is an error.  `noAttackNote` is what a report adds when the leaf it
reports is solved, or one the search is stuck at, and no trace was asked for. -/
private def certifyCurrentLeafCore (tacticName failureHint : String)
    (refsStx? : Option Syntax) (fuel : Nat) (lemmasStx? : Option Syntax)
    (attack? : Option (Expr × AttackOver) := none) (overEveryTrace : Bool := false)
    (noAttackNote : List String := []) :
    TacticM Unit := do
  let g ← getMainGoal
  let (plan, table?, graph?) ← g.withContext
      (α := Search.LeafPlanData × Option (Expr × Expr) × Option GraphData) do
    let (sig, registry, _, ctx) ← parseInteractiveGoal g
    let criteria? ← if overEveryTrace then pure none
      else pure (some (← recoverNonRedundantHyp).1)
    -- the registry's graph sources, which the search reads as the kernel will
    let graph? ← graphSources? tacticName registry criteria?
    let refsExpr ← graphRefs registry refsStx? overEveryTrace graph?
    -- the lemmas seeded into the leaf, which a report's solved check exempts
    let lemmasExpr ← elabLemmas registry lemmasStx?
    let fuelE := mkNatLit fuel
    let D ← if overEveryTrace then
        withTheoryLeaves registry
          (← criteriaData (← mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some registry]))
      else searchCriteria
    -- the registry's source table, which the search reads as the kernel will
    let table? ← sourceTable? tacticName registry criteria?
    let D ← match graph?, table? with
      | some G, _ => pure (← withGraphData sig registry D table? G).1
      | none, some (T, _) => mkAppM ``CriteriaData.withTable #[D, T]
      | none, none => pure D
    -- the search runs compiled, here in the elaborator: no axiom, no kernel work; it runs once,
    -- and a failure is reported from that search
    let raise := toExpr s!"`{tacticName} {fuel * 2}`"
    let want ← wantedE sig (attack?.map fun (ψ, over) => (ψ, over.builtinCriteria?, "attack"))
    let probablyFalse := if overEveryTrace then [Search.noTraceNote] else noAttackNote
    -- PROBE (every-trace-speed): native symbol equality, as the option says
    Tamalean.Core.Probe.probeNativeSymEq.set (tamalean.probe.nativeSymEq.get (← getOptions))
    -- PROBE (every-trace-speed): the phases of the search and its report, timed
    if tamalean.probe.phases.get (← getOptions) then
      let txt ← evalProbePhases (← mkAppM ``probePhases
        #[registry, refsExpr, D, lemmasExpr, fuelE, ctx])
      let mirror ← evalProbePhases (← mkAppM ``probeSearch #[registry, refsExpr, D, fuelE, ctx])
      logInfo s!"PROBE phases of {tacticName}:\n{txt}\n{mirror}"
    -- the plan comes with an explicit leaf for every case, hinted
    let tProbe ← IO.monoMsNow
    let cheap := tamalean.probe.cheapReport.get (← getOptions)
    let certifyE ← if tamalean.probe.tableBudget.get (← getOptions) then
        mkAppM ``certifyDataBudget
          #[registry, refsExpr, D, lemmasExpr, fuelE, ctx, raise, want, toExpr probablyFalse,
            toExpr cheap]
      else
        let fn := if cheap then ``certifyDataCheap else ``Search.certifyData
        mkAppM fn #[registry, refsExpr, D, lemmasExpr, fuelE, ctx, raise, want,
          toExpr probablyFalse]
    let answer ← profileitM Exception "tamalean search" (← getOptions) <| evalCertify certifyE
    if tamalean.probe.timing.get (← getOptions) then
      let kind := match answer with
        | .plan _ => "plan" | .trace .. => "trace" | .failure _ => "failure"
      logInfo s!"PROBE {tacticName} [{tamalean.probe.allTraces.get (← getOptions)}]: search \
        {(← IO.monoMsNow) - tProbe} ms, {kind}"
    let d ← match answer with
      | .plan d => pure d
      | .trace w₀ text₀ =>
          let some (ψ, over) := attack?
            | throwError "{tacticName}: the search returned a trace that was not asked for"
          -- the trace reported: its redundancy elimination under the criteria the leaf was
          -- entered over (the statement's, or the model's for a lemma over every trace), where
          -- that changes it and the same Boolean is true on the result
          let criteria := match over with
            | .everyTrace => "the model's criteria"
            | _ => "the statement's criteria"
          let (w, text, note) ← match ← eliminatedTrace sig registry (← recoverNonRedundantHyp).1
              D ψ over.builtinCriteria? "attack" w₀ with
            | .eliminated w' text' =>
                pure (w', text', s!"\nThe redundancy elimination of {criteria} changes the trace \
                  built from a leaf of the search ({w₀.length} steps) into the one below.")
            | .rejected fails why =>
                -- over the built-in criteria the kernel checks that they keep the trace
                pure (w₀, text₀, if over.builtinCriteria? then "" else
                  s!"\n{(rejectedNote "attack" criteria fails why).capitalize}; the trace below \
                    is the one built from a leaf of the search.")
            | .unchanged => pure (w₀, text₀, "")
          let wE ← witnessE (← mkSymCtx tacticName sig registry) w
          -- the kernel evaluates the check: only a trace it accepts is reported as an attack
          let chk := witnessCheckE sig registry ψ wE
          let chk := if over.builtinCriteria? then
              mkApp2 (mkConst ``and) chk (mkAppN (mkConst ``Witness.nonRedundantB) #[sig, registry, D, wE])
            else chk
          let (ok, ms) ← kernelAccepts chk
          unless ok do
            throwError "{tacticName}: the search failed, and the kernel does not confirm the \
              trace built from one of its open leaves, which the compiled check accepts as an \
              attack; so no attack is reported, and the leaf stays a candidate:\n{text}"
          if tamalean.certifyStats.get (← getOptions) then
            logInfo s!"{tacticName}: attack of {w.length} steps, checked by the kernel in {ms} ms"
          let trace := s!"attack trace ({w.length} steps; ~n is a fresh name, $c a public \
            name):\n{text}"
          match over with
          | .everyTrace =>
              throwError "{tacticName}: the lemma is false: the search found an attack, and the \
                kernel checked that it is a trace of the model that violates the lemma\
                {note}\n{trace}"
          | .builtinCriteria =>
              -- the strong form: the trace is one the criteria keep, which the check decides
              throwError "{tacticName}: the lemma is false over non-redundant traces: the search \
                found an attack, and the kernel checked that it is a trace of the model that \
                violates the lemma's formula and passes the model's redundancy criteria, the \
                built-in ones, which `Witness.nonRedundantB` decides{note}\n{trace}"
          | .bridge why =>
              -- the general form: the bridge takes the trace to the traces the criteria keep
              throwError "{tacticName}: the lemma is false over non-redundant traces: the search \
                found an attack, and the kernel checked that it is a trace of the model that \
                violates the lemma's formula.  The kernel's check of a trace does not decide \
                these criteria ({why}), and need not: the formula is bridgeable, so the \
                trace's redundancy elimination is a trace they keep that violates it too \
                (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`){note}\n{trace}"
      | .failure msg =>
          let note ← sourcesNote registry refsExpr refsStx? msg
          throwError "{tacticName}: {msg}\n{note}{failureHint}"
    return (d, table?, graph?)
  -- the statistics of the plan as checked: a leaf in Lean's context that falls back is counted
  -- with its reflected closer
  let tClose ← IO.monoMsNow
  let d ← closeCurrentLeafWithLeaves tacticName refsStx? plan overEveryTrace table? graph?
  if tamalean.probe.timing.get (← getOptions) then
    logInfo s!"PROBE {tacticName}: closed in {(← IO.monoMsNow) - tClose} ms"
  if tamalean.certifyStats.get (← getOptions) then
    logInfo (leafPlanStats tacticName
      (if overEveryTrace then "every trace" else "non-redundant traces") d)
    logInfo (leafPlanCensus tacticName d)

/-- `certify_leaf [fuel] [using refs] [with lemmas]` — seed the lemmas into the current
interactive leaf (the registry's `DefaultLemmas` without a `with` clause; not those the leaf
already holds), run compiled, untrusted plan search from it, then verify the emitted plan in the
kernel.  The finisher of mixed-mode proofs: guide the interesting steps by name, and let the
search close the remaining branch. -/
def certifyLeafCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  seedWithClause lemmasStx?
  certifyCurrentLeafCore "certify_leaf"
    "(continue by hand from this leaf with \
`steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)"
    refsStx? fuel lemmasStx?

/-- **A goal a trace proves against the full attacker, from the same goal against the registry's
attacker**: for a goal over `registry.withDestructorConstructions`, the main goal is closed by the
inclusion (`ModuloTheory.sat_withDestructorConstructions_of_sat`,
`ModuloTheory.not_holds_withDestructorConstructions_of_not_holds`, and over normalized traces
`TraceFormula.…`), which needs no condition on the formula, applied to a new main goal, the same
statement over `registry`.  Returns the goal that new one is, and `registry`; any other goal is
left as it is, with `none`. -/
def liftFullAttackerWitness (goal : Witness.Tactic.WitnessGoal) :
    TacticM (Witness.Tactic.WitnessGoal × Option Expr) := do
  let some base ← fullRegistryBase? goal.registry | return (goal, none)
  let g ← getMainGoal
  g.withContext do
    let inst? ← goal.inst?.mapM fun _ => do
      synthInstance (← mkAppM `Tamalean.Core.ModuloTheory #[base])
    let φ := if goal.attack then goal.formula.appArg! else goal.formula
    let (stmt, lift) ← match inst?.isSome, goal.attack with
      | true, false => pure (← mkAppM `Tamalean.Core.ModuloTheory.Sat #[base, φ],
          `Tamalean.Core.ModuloTheory.sat_withDestructorConstructions_of_sat)
      | true, true => pure (mkNot (← mkAppM `Tamalean.Core.ModuloTheory.Holds #[base, φ]),
          `Tamalean.Core.ModuloTheory.not_holds_withDestructorConstructions_of_not_holds)
      | false, false => pure (← mkAppM `Tamalean.Core.TraceFormula.Sat #[base, φ],
          `Tamalean.Core.TraceFormula.sat_withDestructorConstructions_of_sat)
      | false, true => pure (mkNot (← mkAppM `Tamalean.Core.TraceFormula.Holds #[base, φ]),
          `Tamalean.Core.TraceFormula.not_holds_withDestructorConstructions_of_not_holds)
    let m ← mkFreshExprSyntheticOpaqueMVar stmt (← g.getTag)
    let pf ← mkAppM lift #[m]
    unless ← isDefEq (← g.getType) (← inferType pf) do
      throwError "certify: the goal against the full attacker is not the statement the \
        inclusion proves{indentExpr (← inferType pf)}"
    g.assign pf
    replaceMainGoal [m.mvarId!]
    return ({ goal with registry := base, inst? }, some base)

/-- **The model without its ground equations** that `registry` declares (`GroundBase`), where
it declares one. -/
def groundBase? (registry : Expr) : MetaM (Option Expr) := do
  let sig := (← whnfR (← inferType registry)).getAppArgs[0]!
  let base ← mkFreshExprMVar (mkApp (mkConst ``GRuleRegistry) sig)
  let some _ ← synthInstance? (mkApp3 (mkConst ``GroundBase) sig registry base) | return none
  return some (← instantiateMVars base)

/-- **`certify` on a goal a trace proves** (`Witness.Tactic.witnessGoal?`,
`Witness.Tactic.nonRedundantGoal?`): an exists-trace lemma, or the negation of an all-traces
lemma, over every trace or over non-redundant traces.  The trace is built from the search for a
proof of
the opposite all-traces lemma (the lemma itself, for its negation; the negation of the formula,
for an exists-trace lemma) **over non-redundant traces**: the traces the goal's criteria keep,
or, for a goal over every trace, the model's, which keep every trace when it declares none.  That
lemma is stated over them on a goal of its own, which is entered as it is, with no bridge, and
then discarded: only the trace is used, and a non-redundant trace is a trace.  So the goal's
formula may mention `KU`.  The search takes the steps it takes for `certify` on that lemma, and
stops at the first leaf whose trace passes the witness check, compiled (`Search.Wanted.accepts`),
as Tamarin stops at its first solved constraint system (`Search.witnessData`).  Where no leaf
gives a trace, the plan search runs as for `certify`, and its answer is taken.  The goal is closed as `witness` closes it (`closeWithWitness`), so the
kernel evaluates the check, and the search leaves nothing in the proof.

The trace is first run through the redundancy elimination of those criteria (`eliminatedTrace`):
where that changes it and the same check passes on the result, the result proves the goal.  Where
the check fails on the result, the trace as built proves the goal, and a note says why: for a
formula that mentions `KU`, the elimination can remove the violation of an attack, or the
witness, which the note then says, with the trace.

A goal over non-redundant traces needs more than a trace: the criteria must keep it, or the
bridge must take it to them (`Witness.Tactic.keptBy`).  Over the built-in criteria without normal
construction, which `Witness.nonRedundantB` decides, the search asks its leaves for a trace they
keep, and the goal is closed with the proof that they keep it
(`Witness.Tactic.builtinKeeps?`, `closeWithNonRedundantWitness`), in which the kernel also
evaluates the criteria on the witness.  Over other criteria, where the formula is bridgeable, any
trace of the model will do, and the goal is closed through the bridge
(`closeWithBridgedWitness`); where it is not, the goal is refused before the search.

When the search succeeds, no non-redundant trace proves the goal: a goal over non-redundant
traces is false.  For a goal over every trace, where the bridge applies to the formula, no trace
proves it, and it is false; where it does not (the formula mentions `KU`, say), a redundant trace
still may, and the report says that, and that a trace can be supplied with `witness w`.  When no
leaf gives a trace, the report says why the leaf it reports gives none.

**Against the full attacker** (`registry.withDestructorConstructions`) the goal is proved from the
same goal against the registry's attacker, whose trace is one of the full attacker's, by the
inclusion, which needs no condition on the formula (`liftFullAttackerWitness`).  Where the search
proves that no trace of the registry's attacker will do, that says nothing about the full
attacker unless the bridge to it applies to the formula (`fullAttackerBridge?`), and the report
says which.

**Over a model with ground equations** (`GroundBase registry base`, which `tamarin_theory`
declares) a goal over every trace is searched for over `base`, the model without them, whose
sources the search has (`groundBase?`); the kernel checks the trace over `registry` itself, as
`witness` does.  Where the search over `base` proves the opposite lemma, that says nothing about
`registry`, and the report says so. -/
def certifyWitnessCore (goal : Witness.Tactic.WitnessGoal) (refsStx? : Option Syntax)
    (fuel : Nat) (lemmasStx? : Option Syntax) : TacticM Unit := do
  -- a goal against the full attacker is proved from the same goal against the registry's
  let (goal, full) ← liftFullAttackerWitness goal
  let g ← getMainGoal
  let noun := if goal.attack then "attack" else "witness"
  let sig := (← whnfR (← inferType goal.registry)).getAppArgs[0]!
  -- a goal over every trace of a model with ground equations is searched for over the model
  -- without them; the kernel checks the trace over the goal's registry
  let base? ← if goal.criteria?.isSome then pure none else groundBase? goal.registry
  let searched := base?.getD goal.registry
  -- the all-traces lemma whose failed search gives the trace
  let lemmaφ := if goal.attack then goal.formula.appArg!
    else mkApp2 (mkConst ``TraceFormula.neg) sig goal.formula
  -- stated over the traces the goal's criteria keep, else the model's: every trace, when it
  -- declares none
  let R ← match goal.criteria?, ← modelCriteria? searched with
    | some R, _ | none, some R => pure R
    | none, none => mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some searched]
  -- a goal over non-redundant traces also takes the proof that its criteria keep the trace,
  -- where `Witness.nonRedundantB` decides them, or else the bridge, where the formula is
  -- bridgeable: without either the goal is refused here
  let keptBy? : Option Witness.Tactic.KeptBy ← match goal.criteria? with
    | some R => pure (some (← Witness.Tactic.keptBy sig goal.registry R
        (if goal.attack then goal.formula.appArg! else goal.formula)))
    | none => pure none
  -- the trace must pass `Witness.nonRedundantB` only where that check decides the criteria
  let builtinCriteria := match keptBy? with
    | some (.criteria _) => true
    | _ => false
  let lemmaTy ← mkAppM `Tamalean.Core.TraceFormula.HoldsNonRedundant #[searched, R, lemmaφ]
  let criteria := if goal.criteria?.isSome then "the statement's criteria"
    else "the model's criteria"
  let saved ← saveState
  -- `none`: the search proved the lemma; otherwise the trace, its length and text, and the note a
  -- trace reported as built, its redundancy elimination rejected, gets
  let outcome : Option (Except String (Expr × Nat × String × Option String)) ← try
      setGoals [(← mkFreshExprMVar lemmaTy).mvarId!]
      enterSeed "certify"
      if (← getGoals).isEmpty then pure none
      else
        seedWithClause lemmasStx?
        let leaf ← getMainGoal
        leaf.withContext do
          let (sig, registry, _, ctx) ← parseInteractiveGoal leaf
          let refsExpr ← elabRefs registry refsStx?
          let lemmasExpr ← elabLemmas registry lemmasStx?
          let D ← searchCriteria
          let raise := toExpr s!"`certify {fuel * 2}`"
          let want := mkAppN (mkConst ``Search.Wanted.mk)
            #[sig, goal.formula, toExpr builtinCriteria, mkStrLit noun]
          -- the search stops at the first leaf that gives a trace (`Search.witnessData`); only
          -- whether it finds a plan matters: none is checked
          match ← profileitM Exception "tamalean search" (← getOptions) <| evalCertify
              (← mkAppM ``Search.witnessData
                #[registry, refsExpr, D, lemmasExpr, mkNatLit fuel, ctx, raise, want,
                  toExpr ([] : List String)]) with
          | .plan _ => pure none
          | .trace w₀ text₀ =>
              -- the trace reported: its redundancy elimination under `R`, where that changes it
              -- and the same Boolean is true on the result
              let (w, text, note?) ← match ← eliminatedTrace sig registry R D goal.formula
                  builtinCriteria noun w₀ with
                | .eliminated w' text' => pure (w', text', none)
                | .rejected fails why =>
                    -- over the built-in criteria the kernel checks that they keep the trace
                    pure (w₀, text₀,
                      if builtinCriteria then none else some (rejectedNote noun criteria fails why))
                | .unchanged => pure (w₀, text₀, none)
              pure (some (.ok (← witnessE (← mkSymCtx "certify" sig registry) w, w.length, text,
                note?)))
          | .failure msg => pure (some (.error msg))
    finally saved.restore
  -- against the full attacker: whether the bridge to it takes the formula
  let fullObstacle? : Option (Option FullAttackerObstacle) ← full.mapM fun base => do
    match ← fullAttackerBridge? base lemmaφ with
    | .ok _ => pure none
    | .error o => pure (some o)
  -- where the search ran over the model without its ground equations
  let baseNote := match base? with
    | some b => m!"The search ran over `{b}`, the model without its ground equations \
        (`GroundBase`).\n"
    | none => m!""
  match outcome with
  | none =>
      if let some b := base? then
        throwError "certify: the search for a {noun} ran over `{b}`, the model without its \
          ground equations (`GroundBase`), and found a proof of \
          {if goal.attack then "the lemma" else "the formula's negation"} there.  That says \
          nothing about the goal's registry, which has them.  A trace can be supplied with \
          `witness w`."
      if goal.criteria?.isSome then
        if goal.attack then
          throwError "certify: the lemma holds over non-redundant traces: the search found a \
            proof of it, so no non-redundant trace violates it"
        else
          throwError "certify: no non-redundant trace satisfies the formula: the search found a \
            proof of its negation over non-redundant traces"
      -- a proof over non-redundant traces is one over every trace where the bridge applies
      let obstacle? ← match ← bridge? goal.registry lemmaφ with
        | .error (.formula why) => pure (some why)
        | _ => pure none
      -- against the full attacker, where the bridge to it applies too
      if let some fullObs? := fullObstacle? then
        match fullObs? with
        | none =>
            if goal.attack then
              throwError "certify: the lemma holds against the full attacker: the search found a \
                proof of it against the registry's attacker, which the bridge to the full \
                attacker carries over, so no trace violates it"
            else
              throwError "certify: no trace of the full attacker satisfies the formula: the \
                search found a proof of its negation against the registry's attacker, which the \
                bridge to the full attacker carries over"
        | some o =>
            let (noTrace, proved) := if obstacle?.isSome
              then ("no non-redundant trace", " over non-redundant traces") else ("no trace", "")
            let (what, does) := if goal.attack then ("a proof of it", "violate the lemma")
              else ("a proof of its negation", "satisfy the formula")
            throwError "certify: {noTrace} of the registry's attacker can {does}: the search \
              found {what}{proved}.  That says nothing about the full attacker, which also \
              applies destructors: the bridge to it does not apply ({o.why}), so a trace in \
              which the attacker applies a destructor may still {does}.  A trace can be \
              supplied with `witness w`."
      match obstacle?, goal.attack with
      | none, true =>
          throwError "certify: the lemma holds: the search found a proof of it, so no trace \
            violates it"
      | none, false =>
          throwError "certify: no trace satisfies the formula: the search found a proof of its \
            negation"
      | some why, true =>
          throwError "certify: no non-redundant trace violates the lemma: the search found a \
            proof of it over non-redundant traces.  That says nothing about every trace: the \
            bridge to non-redundant traces does not apply ({why}), so a redundant trace may \
            still violate the lemma.  A trace can be supplied with `witness w`."
      | some why, false =>
          throwError "certify: no non-redundant trace satisfies the formula: the search found a \
            proof of its negation over non-redundant traces.  That says nothing about every \
            trace: the bridge to non-redundant traces does not apply ({why}), so a redundant \
            trace may still satisfy the formula.  A trace can be supplied with `witness w`."
  | some (.error msg) =>
      let searchedFor := if goal.attack then "the lemma" else "the formula's negation"
      let fullNote := match fullObstacle? with
        | some (some o) => s!"The search ran against the registry's attacker, and the bridge to \
            the full attacker does not apply ({o.why}): a trace in which the attacker applies a \
            destructor may still be {if goal.attack then "an attack" else "a witness"}.\n"
        | _ => ""
      throwError "certify: no {noun} trace: the search for a proof of {searchedFor} failed, \
        and none of its open leaves gives a trace.  Its report:\n{msg}\n{fullNote}{baseNote}\
        (supply the trace by hand with `witness w`.)"
  | some (.ok (w, steps, text, note?)) =>
      -- a trace found over the model without its ground equations: the same check over the
      -- goal's registry, compiled, only for the error message
      if let some b := base? then
        let report ← Witness.Tactic.witnessReport goal sig w
        unless report.isEmpty do
          throwError "certify: the trace the search found over `{b}`, the model without its \
            ground equations, is no {noun} over the goal's registry: {report}\n{text}"
      if tamalean.certifyStats.get (← getOptions) then
        let chk := witnessCheckE sig goal.registry goal.formula w
        let chk ← if builtinCriteria then
            pure (mkApp2 (mkConst ``and) chk (mkAppN (mkConst ``Witness.nonRedundantB)
              #[sig, goal.registry, ← criteriaData R, w]))
          else pure chk
        let (_, ms) ← kernelAccepts chk
        logInfo s!"certify: {noun} of {steps} steps, checked by the kernel in {ms} ms\n{text}"
      match keptBy? with
      | some (.criteria keeps) =>
          Witness.Tactic.closeWithNonRedundantWitness g goal sig R w (keeps w)
      | some (.bridge hb) => Witness.Tactic.closeWithBridgedWitness g goal sig R w hb
      | none => Witness.Tactic.closeWithWitness g goal sig w
      replaceMainGoal []
      -- a trace reported as built, its redundancy elimination rejected: why, with the trace
      if let some note := note? then
        logInfo s!"certify: {note}; the goal is proved by the trace as built ({steps} steps; ~n \
          is a fresh name, $c a public name):\n{text}"

/-- `certify [fuel] [using refs] [with lemmas]` — seed the lemmas (the registry's
`DefaultLemmas` without a `with` clause), synthesize compiled, verify in the kernel.

The goal is entered over non-redundant traces (`enterSeed`, `refute_enter`'s entry, with the
seed left as the goal unchecked: the search's plan closes it): a statement over them as
it is, and a lemma over every trace through the bridge.  Where the bridge does not apply, the
goal is refused there, before any search, with the reason and the two ways forward
(`bridgeRejection`).  The search runs over the traces the criteria keep (it splits pairs eagerly,
merges, orders, and closes a leaf by a forbidden pattern of the criteria), and its plan is
checked there with `checkLeafPlan`, with an explicit leaf for every case: the leaves Lean's
automation closes are closed in Lean's context, the others by the reflected closer the search
names (`closeWithLeafPlan`).

When the search fails, a trace is built from its open leaves, and one the kernel accepts as an
attack is reported (`certifyCurrentLeafCore`): the trace built, or its redundancy elimination
under the statement's criteria where that changes it and is accepted too (`eliminatedTrace`).
An exists-trace goal, and the negation of a lemma, are proved by such a trace
(`certifyWitnessCore`).  What the kernel checks of the trace
is what the statement is over (`AttackOver`): a lemma over every trace, entered through the
bridge, takes the witness check alone; a statement over the traces the built-in criteria keep
takes that check and the criteria, which `Witness.nonRedundantB` decides
(`Witness.Tactic.builtinKeeps?`), and the lemma is false over them whatever its formula; a
statement over other criteria (normal construction for Diffie–Hellman and xor, union elements
for multiset, a model's own) takes the witness check alone, and the lemma is false over them by
the bridge, where its formula is bridgeable.  Where it is not, no trace is built, and the report
says why. -/
def certifyCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  let t ← (← getMainGoal).getType
  -- a goal proved by a trace: the trace is built from the search for the opposite lemma
  if let some goal ← Witness.Tactic.witnessGoal? t then
    certifyWitnessCore goal refsStx? fuel lemmasStx?
    return
  if let some goal ← Witness.Tactic.nonRedundantGoal? t then
    certifyWitnessCore goal refsStx? fuel lemmasStx?
    return
  -- what an attack on the lemma must satisfy: its negation, and the criteria where the statement
  -- is over the traces the built-in criteria keep, which `Witness.nonRedundantB` decides
  let negE : Expr → Expr → MetaM (Option (Expr × Expr)) := fun registry φ => do
    let sig := (← whnfR (← inferType registry)).getAppArgs[0]!
    let φ ← instantiateMVars φ
    let ψ := mkApp2 (mkConst ``TraceFormula.neg) sig φ
    return if ψ.hasFVar || ψ.hasExprMVar then none else some (sig, ψ)
  -- where no trace is asked for over other criteria, why, for a report at a solved leaf
  let mut noAttackNote : List String := []
  let attack? : Option (Expr × AttackOver) ← match ← readStatement t with
    | .holds (some registry) φ | .holdsNormalized registry φ =>
        pure ((← negE registry φ).map fun (_, ψ) => (ψ, .everyTrace))
    | .holdsNonRedundant registry R φ =>
        match ← negE registry φ with
        | none => pure none
        | some (sig, ψ) =>
            -- over the built-in criteria the trace must pass `Witness.nonRedundantB`, which
            -- decides them; over others (normal construction, union elements, a model's own) it
            -- need not, and the bridge takes it to them, where the formula is bridgeable
            match ← Witness.Tactic.builtinKeeps? sig registry R with
            | .ok _ => pure (some (ψ, .builtinCriteria))
            | .error why =>
                match ← bridgeableProof? (← instantiateMVars φ) with
                | .ok _ => pure (some (ψ, .bridge why))
                | .error whyBridge =>
                    noAttackNote := [s!"no attack is built: the kernel's check of a trace does \
                      not decide these criteria ({why}), and the bridge, which would take a \
                      trace of the model to the traces they keep, does not apply \
                      ({whyBridge})"]
                    pure none
    | _ => pure none
  -- a lemma the bridge does not take to non-redundant traces is refused here
  enterSeed "certify"
  if (← getGoals).isEmpty then return
  seedWithClause lemmasStx?
  certifyCurrentLeafCore "certify"
    "(continue by hand from `refute_enter` with \
`steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)"
    refsStx? fuel lemmasStx? (attack? := attack?) (noAttackNote := noAttackNote)

/-- `certify_all_traces [fuel] [using refs] [with lemmas]` — prove an all-traces lemma **over
every trace**: `ModuloTheory.Holds registry φ`, or `TraceFormula.Holds registry φ` over
normalized traces.  The search runs without redundancy criteria, and the kernel checks its plan,
with an explicit leaf for every case, with the data of no criteria, through
`checkLeafPlan_sound_all`, the leaves Lean's automation closes closed in Lean's context: the proof
uses neither the bridge to non-redundant traces nor the criteria.  So it is there for a lemma the bridge does not apply to (one that
mentions `KU`, say), and a lemma it proves holds on every valid trace.

**It only proves.**  It builds and checks no trace: a failed search reports its dead end, and
when that leaf is solved, so that the lemma is probably false, or one the search is stuck at, the
report points to `certify`, which builds a trace from a search over non-redundant traces and has
the kernel check it (`Search.noTraceNote`).  An exists-trace goal, the negation of a lemma, and a
statement over non-redundant traces are `certify`'s.

**Its sources are certified over every trace.**  Without a `using` clause it uses the registry's
`DefaultSources` and not its `DefaultSourcesUnderCriteria`; sources of a `using` clause that are
certified only under the model's criteria are refused, by name, before the search
(`sourcesCertificate`). -/
def certifyAllTracesCore (refsStx? : Option Syntax) (fuel : Nat := 26)
    (lemmasStx? : Option Syntax := none) : TacticM Unit := do
  let t ← (← getMainGoal).getType
  let refuse : String → TacticM Unit := fun what => throwError "certify_all_traces: this \
    tactic proves an all-traces lemma over every trace (`ModuloTheory.Holds registry φ`, \
    `TraceFormula.Holds registry φ`) and nothing else, and this goal is {what}"
  if let some goal ← Witness.Tactic.witnessGoal? t then
    refuse (if goal.attack then "the negation of a lemma, which a trace proves: use `certify`"
      else "an exists-trace lemma, which a trace proves: use `certify`")
  if (← Witness.Tactic.nonRedundantGoal? t).isSome then
    refuse "stated over non-redundant traces: use `certify`"
  match ← readStatement t with
  | .holds (some _) _ | .holdsNormalized .. => pure ()
  | .holdsNonRedundant .. => refuse "stated over non-redundant traces: use `certify`"
  | _ => refuse "neither"
  enterSeedOverEveryTrace
  -- the sources need a certificate over every trace: one certified only under the model's
  -- criteria is refused here, before any search
  let leaf ← getMainGoal
  leaf.withContext do
    let (_, registry, _, _) ← parseInteractiveGoal leaf
    discard <| sourcesCertificate (← elabRefs registry refsStx? (overEveryTrace := true))
  seedWithClause lemmasStx?
  certifyCurrentLeafCore "certify_all_traces"
    "(there are no step tactics over every trace: to continue by hand, state the lemma over \
non-redundant traces and enter it with `refute_enter`.)"
    refsStx? fuel lemmasStx? (overEveryTrace := true)

/-! ## Tactic surface

One syntax per tactic.  The optional clauses come in this order: a fuel bound (default 26),
`using refs` (else the registry's default sources, `defaultSources`) and `with lemmas` (else the
registry's `DefaultLemmas`, for the tactics that seed lemmas).  A fact, action or metavariable a
step names, and its 1-based index, are `colGt`-guarded (like core's `intro`): a following line's
tactic is never mistaken for an argument. -/

private def rawOf (s? : Option (TSyntax `term)) : Option Syntax := s?.map (·.raw)

private def fuelOf (fuel? : Option (TSyntax `num)) : Nat := (fuel?.map (·.getNat)).getD 26

/-- `refute_enter [using refs]` — reflect a `tamarinProperty` goal, or a statement over
non-redundant traces, into its seed constraint context, leaving the goal
`CtxRealized registry dt ctx → False` for the step tactics, over non-redundant traces
(`hnonredundant` is in scope).  A lemma over every trace that the bridge does not take there is
refused. -/
syntax (name := refuteEnterStx) "refute_enter" (" using " term)? : tactic

/-- `check plan [using refs]` — prove a `tamarinProperty` goal, or a statement over non-redundant
traces, by the plan `plan` (a `Plan`, whose reductions may omit the cases the search's syntactic
closer closes at once): the plan gets an explicit leaf for every case, the kernel checks it with
`checkLeafPlan`, and every leaf, which the search must judge closed, is closed in Lean's context
or by the reflected closer the search names.  A lemma over every trace is taken to non-redundant
traces through the bridge, and refused where the bridge does not apply.  Without `using`, with
the registry's default sources (its `DefaultSourcesUnderCriteria`, if it registered any, then its
`DefaultSources`); with it, with the certified source refinements `refs`.  Either list needs a
certificate: over every trace (`CertifiedSources`), or over the traces the criteria keep
(`CertifiedSourcesOn`). -/
syntax (name := checkStx) "check " term (" using " term)? : tactic

/-- `check_open plan [using refs]` — `check`, but a leaf no closer of the search closes is closed
in Lean's context too, as by `grind_leaf`.  A leaf `omega` and `grind` do not close is an error.
Sources as for `check`. -/
syntax (name := checkOpenStx) "check_open " term (" using " term)? : tactic

/-- `check_open_partial plan [using refs]` — `check_open`, but a leaf `omega` and `grind` do not
close is left to the user's own tactics, realized: the goal `False`, with the leaf's constraints
as hypotheses (as `realize` states them) and `hnonredundant` in scope. -/
syntax (name := checkOpenPartialStx) "check_open_partial " term (" using " term)? : tactic

/-- `rstep r [using refs]` — apply the reduction `r`: a case the search's syntactic closer closes
is closed at once in Lean's context, and every other case is a goal. -/
syntax (name := rstepStx) "rstep " term (" using " term)? : tactic

/-- `rclose [using refs]` — close the leaf if a closer of the search closes it: in Lean's context,
or by the reflected closer the search names. -/
syntax (name := rcloseStx) "rclose" (" using " term)? : tactic

/-- `chase [using refs]` — the search's next step at this leaf: close it if it closes at once,
else take the first accepted move.  `chase F [n] [using refs]` — find where the fact named `F`
(the `n`-th such fact, when there are several) came from (`producer`; `producerAt` for an
occurrence of a pattern that is not its frontmost). -/
syntax (name := chaseStx)
  "chase" (ppSpace colGt ident (ppSpace colGt num)?)? (" using " term)? : tactic

/-- `origin A [n] [using refs]` — find the step that emitted the observed action named `A` (the
`n`-th such action, when there are several) (`solveAction`). -/
syntax (name := originStx)
  "origin " colGt ident (ppSpace colGt num)? (" using " term)? : tactic

/-- `collide n [using refs]` — the steps that consume `Fr(?n)` are one step, and so are the steps
of `fr` that generate `?n` (`freshUnique`). -/
syntax (name := collideStx) "collide " colGt num (" using " term)? : tactic

/-- `close_suffix [using refs]` — close the leaf by the saturation suffix. -/
syntax (name := closeSuffixStx) "close_suffix" (" using " term)? : tactic

/-- `saturate [using refs]` — `close_suffix`. -/
syntax (name := saturateStx) (priority := high) "saturate" (" using " term)? : tactic

/-- `refute [fuel] [using refs]` — run the search's greedy driver from this leaf, with the fuel
`fuel` (26 by default), leaving the leaves it cannot close as goals. -/
syntax (name := refuteStx) "refute" (ppSpace num)? (" using " term)? : tactic

/-- `certify [fuel] [using refs] [with lemmas]` — prove a lemma: the search synthesizes a plan,
compiled, over the traces the model's redundancy criteria keep, and the kernel checks it there,
with an explicit leaf for every case; the leaves `omega` and `grind` close (with the translation
lemmas `tamalean_leaf`) are closed in Lean's context, the others (contradictions modulo an
equational theory, forbidden patterns) by the reflected closer the search names.  A lemma
stated over every trace is taken there through the bridge, and one stated against the full
attacker (a `tamarinProperty`) through the bridge to the registry's attacker first.  Where
the bridge does not apply (the formula mentions `KU`, has a time point that no action or
equality with a guarded time point guards, or is not closed), `certify` refuses the goal at once: state the lemma over non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry φ`), or prove it over every trace with
`certify_all_traces`.  With `set_option tamalean.nativeCheck true` (development mode) compiled
code checks the plan instead, and the proof relies on the Lean compiler; see
`tamalean.nativeCheck`.  When the search fails, `certify` builds a trace from its open leaves and
reports one the kernel accepts as an attack.  An exists-trace goal, or the negation of a lemma,
is proved by such a trace, which the kernel checks as it checks the trace of `witness w`; such a
goal may mention `KU`.  Over non-redundant traces (`ModuloTheory.SatNonRedundant registry φ`,
`¬ ModuloTheory.HoldsNonRedundant registry φ`) the kernel also evaluates the built-in criteria on
the trace, where they are the model's; over other criteria (an equational builtin's, a model's
own) the trace is taken to the traces they keep through the bridge, where the formula is
bridgeable, and such a goal is refused where it is not.  The sources need a certificate over
every trace (`CertifiedSources`) or over the traces the criteria keep (`CertifiedSourcesOn`);
without `using` they are the registry's `DefaultSourcesUnderCriteria`, if it has any, then its
`DefaultSources`. -/
syntax (name := certifyStx)
  "certify" (ppSpace num)? (" using " term)? (" with " term)? : tactic

/-- `certify_leaf [fuel] [using refs] [with lemmas]` — `certify` on the current leaf. -/
syntax (name := certifyLeafStx)
  "certify_leaf" (ppSpace num)? (" using " term)? (" with " term)? : tactic

/-- `certify_all_traces [fuel] [using refs] [with lemmas]` — prove an all-traces lemma over every
trace (`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`): the search runs without
redundancy criteria, and the kernel checks its plan with `checkLeafPlan` and the data of no
criteria, the leaves Lean's automation closes closed in Lean's context.  For a lemma the bridge to
non-redundant traces does not apply to, such as one that mentions `KU`.  It only proves: it
builds no trace, and a failure whose leaf is solved, or one the search is stuck at, points to
`certify`, which does.  The sources need a certificate over every trace (`CertifiedSources`):
without `using` they are the registry's `DefaultSources` alone, and sources certified only under
the model's criteria are refused. -/
syntax (name := certifyAllTracesStx)
  "certify_all_traces" (ppSpace num)? (" using " term)? (" with " term)? : tactic

elab_rules : tactic
  | `(tactic| refute_enter $[using $refs]?) => refuteEnterCore (rawOf refs)
  | `(tactic| check $plan $[using $refs]?) =>
      handPlanCheckCore .check "check" (rawOf refs) plan.raw
  | `(tactic| check_open $plan $[using $refs]?) =>
      handPlanCheckCore .checkOpen "check_open" (rawOf refs) plan.raw
  | `(tactic| check_open_partial $plan $[using $refs]?) =>
      handPlanCheckCore .checkOpenPartial "check_open_partial" (rawOf refs) plan.raw
  | `(tactic| rstep $r $[using $refs]?) => rstepCore r (rawOf refs)
  | `(tactic| rclose $[using $refs]?) => rcloseCore (rawOf refs)
  | `(tactic| chase $[using $refs]?) => chaseCore (rawOf refs)
  | `(tactic| chase $f:ident $[$n:num]? $[using $refs]?) =>
      chaseNamedCore f (n.map (·.getNat)) (rawOf refs)
  | `(tactic| origin $a:ident $[$n:num]? $[using $refs]?) =>
      originNamedCore a (n.map (·.getNat)) (rawOf refs)
  | `(tactic| collide $n:num $[using $refs]?) => collideCore n.getNat (rawOf refs)
  | `(tactic| close_suffix $[using $refs]?) => closeSuffixCore (rawOf refs)
  | `(tactic| saturate $[using $refs]?) => closeSuffixCore (rawOf refs)
  | `(tactic| refute $[$fuel]? $[using $refs]?) => refuteCore (rawOf refs) (fuelOf fuel)
  | `(tactic| certify $[$fuel]? $[using $refs]? $[with $ls]?) =>
      certifyCore (rawOf refs) (fuelOf fuel) (rawOf ls)
  | `(tactic| certify_leaf $[$fuel]? $[using $refs]? $[with $ls]?) =>
      certifyLeafCore (rawOf refs) (fuelOf fuel) (rawOf ls)
  | `(tactic| certify_all_traces $[$fuel]? $[using $refs]? $[with $ls]?) =>
      certifyAllTracesCore (rawOf refs) (fuelOf fuel) (rawOf ls)

end Tamalean.Core.Refutation.Interactive
