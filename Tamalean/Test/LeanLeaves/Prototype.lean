import Tamalean.Test.LeanLeaves.Sound
import Tamalean.Test.LeanLeaves.Cut
import Tamalean.Engine.Tactics.RefutationInteractive
import Batteries.Tactic.OpenPrivate

/-!
# Experiment: `certify` with leaves closed in Lean's context

`leanLeavesCurrentLeaf` is `certify`'s back half with another checker: the search is
`certify`'s (`Search.synthPlanE`), the kernel checks the spine with `checkPlanLeavesM pm lm`
(`checkPlanLeavesM_sound`), and every leaf the masked closer leaves open becomes a theorem of its
own,

    ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → R.NonRedundant dt →
      CtxRealized registry dt leaf → False

proved by a *prelude* (which turns the context into hypotheses) followed by a *closer* (Lean's
automation).  Each leaf is timed: the prelude, every closer tried, the kernel's check of the
leaf's theorem, and, for comparison, the kernel's evaluation of the reflected closer on the same
leaf.  A leaf no closer closes is closed by the reflected closer (and reported), unless
`tamalean.leanLeaves.strict` is set: the experiment measures, it does not give up.

The search still asks the reflected closers whether a branch is closed (`Search.leafCloses`):
they are its untrusted oracle here.  Only who checks the leaf changes.
-/

/-- The mode of the experiment on Lean-context leaves (empty: off).  `noTime`, `noTerm`,
`noLeaf`: the leaf closer without its disjuncts on time points; also without those on terms;
without any.  `noPrune`: also no pruning inside reductions.  `all`: every disjunct (no leaf is
left open: the harness alone). -/
register_option tamalean.leanLeaves : String := {
  defValue := ""
  descr := "experiment: `certify` closes the leaves the named mode leaves open in Lean's context"
}

/-- The prelude that realizes a leaf: `simp` (the one of `check_open`), or `fast`. -/
register_option tamalean.leanLeaves.prelude : String := {
  defValue := "simp"
  descr := "experiment: how a leaf's context becomes hypotheses"
}

/-- The closers tried on a realized leaf, in order, separated by commas. -/
register_option tamalean.leanLeaves.closers : String := {
  defValue := "omega,grind,simp_all"
  descr := "experiment: the tactics tried on a realized leaf, in order"
}

/-- Try every closer on every leaf (for the statistics), not only until one succeeds. -/
register_option tamalean.leanLeaves.tryAll : Bool := {
  defValue := false
  descr := "experiment: try every closer on every leaf"
}

/-- Fail when a leaf is not closed in Lean's context, instead of closing it by the reflected
closer. -/
register_option tamalean.leanLeaves.strict : Bool := {
  defValue := false
  descr := "experiment: a leaf Lean's automation does not close is an error"
}

/-- Print the realized goal of the leaves with these indices (comma separated; `all`). -/
register_option tamalean.leanLeaves.dump : String := {
  defValue := ""
  descr := "experiment: print the realized goals of the named leaves"
}

/-- Log the full message of every failure of a prelude or closer. -/
register_option tamalean.leanLeaves.verbose : Bool := {
  defValue := false
  descr := "experiment: log every failure of a prelude or closer in full"
}

/-- Measure, for every open leaf, the kernel's evaluation of the reflected closer on it and which
of its disjuncts fire (on by default).  Both are instrumentation: switch them off to time the
method itself. -/
register_option tamalean.leanLeaves.measure : Bool := {
  defValue := true
  descr := "experiment: also evaluate the reflected closer on every open leaf, for comparison"
}

/-- Route by the oracle's verdict: a leaf whose first firing disjunct of the reflected closer is
`atomDistinct` or a criteria pattern (the classes Lean's automation does not close) goes to the
reflected closer at once, without a prelude or a closer being tried.  What a production version
would do with a hint in the plan. -/
register_option tamalean.leanLeaves.route : Bool := {
  defValue := false
  descr := "experiment: leaves of the classes that resist go straight to the reflected closer"
}

/-- The heartbeat budget of one closer on one leaf, in the unit of `maxHeartbeats`. -/
register_option tamalean.leanLeaves.heartbeats : Nat := {
  defValue := 400000
  descr := "experiment: the heartbeats a closer may spend on one leaf (in the unit of \
    `maxHeartbeats`); the prelude gets four times as many"
}

namespace Tamalean.Test.LeanLeaves

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

open private planE mkSymCtx fmlE factE patE certifyCurrentLeafCore from
  Tamalean.Engine.Tactics.RefutationInteractive

private unsafe def evalLeavesImpl (e : Expr) : MetaM LeavesD :=
  evalExpr LeavesD (mkConst ``LeavesD) e

@[implemented_by evalLeavesImpl]
def evalLeaves (_e : Expr) : MetaM LeavesD := return default

/-- A mode's pruning filter and leaf closer, as the names of two `CloserSet`s. -/
def modeSets : String → Option (Name × Name)
  | "all" => some (``CloserSet.all, ``CloserSet.all)
  | "noTime" => some (``CloserSet.all, ``CloserSet.noTime)
  | "noTerm" => some (``CloserSet.all, ``CloserSet.noTimeNoTerm)
  | "noLeaf" => some (``CloserSet.all, ``CloserSet.none)
  | "noPrune" => some (``CloserSet.none, ``CloserSet.none)
  | _ => none

/-- A mode, read: `<closers>[+suffix|+suffixP][+dropMerges|+dropConsequences|+dropAll]`.  The
first part names the pruning filter and the leaf closer (`modeSets`); `suffix` cuts the plan at
the closing suffix, `suffixP` after the suffix's `producer` steps; a `drop…` part drops the
single-branch reductions of the named kinds that the spine does not need (`minimizeSpine`). -/
structure Mode where
  pm : Name
  lm : Name
  suffix : Nat := 0
  drop : Name := ``Droppable.none

def Mode.parse (mode : String) : Option Mode := do
  let parts := mode.splitOn "+"
  let (pm, lm) ← modeSets (parts.headD "")
  let mut m : Mode := { pm, lm }
  for part in parts.drop 1 do
    match part with
    | "suffix" => m := { m with suffix := 1 }
    | "suffixP" => m := { m with suffix := 2 }
    | "dropMerges" => m := { m with drop := ``Droppable.merges' }
    | "dropConsequences" => m := { m with drop := ``Droppable.consequences }
    | "dropAll" => m := { m with drop := ``Droppable.everything }
    | _ => none
  return m

def Mode.cuts (m : Mode) : Bool := m.suffix != 0 || m.drop != ``Droppable.none

/-- The configuration of one run, read off the options. -/
structure Cfg where
  mode : String
  prelude : String
  closers : List String
  tryAll : Bool
  strict : Bool
  dump : String
  heartbeats : Nat
  measure : Bool := true
  route : Bool := false

def Cfg.read (mode? : Option String := none) : CoreM Cfg := do
  let o ← getOptions
  return {
    mode := mode?.getD (tamalean.leanLeaves.get o)
    prelude := tamalean.leanLeaves.prelude.get o
    closers := (tamalean.leanLeaves.closers.get o).splitOn "," |>.filter (· ≠ "")
    tryAll := tamalean.leanLeaves.tryAll.get o
    strict := tamalean.leanLeaves.strict.get o
    dump := tamalean.leanLeaves.dump.get o
    heartbeats := tamalean.leanLeaves.heartbeats.get o
    measure := tamalean.leanLeaves.measure.get o
    route := tamalean.leanLeaves.route.get o }

def Cfg.dumps (cfg : Cfg) (k : Nat) : Bool :=
  cfg.dump == "all" || (cfg.dump.splitOn ",").contains (toString k)

/-! ## Preludes and closers, by name -/

/-- The preludes and closers a run can name.  The modules that define more of them extend the
basic table (`Tools.basic`). -/
structure Tools where
  prelude : String → Option (TacticM Unit)
  closer : String → Option (TacticM Unit)

/-- `check_open`'s prelude and the tactics of its cocktail. -/
def Tools.basic : Tools where
  prelude
    | "simp" => some leafPreludeStx
    | _ => none
  closer
    | "omega" => some do evalTactic (← `(tactic| omega))
    | "grind" => some do evalTactic (← `(tactic| grind -abstractProof))
    | "simp_all" => some do evalTactic (← `(tactic| simp_all))
    | "contradiction" => some do evalTactic (← `(tactic| contradiction))
    | _ => none

/-- `t`, and what `u` adds to it. -/
def Tools.orElse (t u : Tools) : Tools where
  prelude n := (t.prelude n).orElse fun _ => u.prelude n
  closer n := (t.closer n).orElse fun _ => u.closer n

def Tools.findPrelude (tools : Tools) (name : String) : TacticM (TacticM Unit) :=
  match tools.prelude name with
  | some t => pure t
  | none => throwError "lean leaves: unknown prelude `{name}`"

def Tools.findCloser (tools : Tools) (name : String) : TacticM (TacticM Unit) :=
  match tools.closer name with
  | some t => pure t
  | none => throwError "lean leaves: unknown closer `{name}`"

/-- One attempt of a closer on a leaf. -/
structure Attempt where
  name : String
  ok : Bool
  ms : Nat
  heartbeats : Nat
  note : String := ""

/-- What happened at one leaf. -/
structure LeafResult where
  idx : Nat
  info : String
  hyps : Nat := 0
  preludeMs : Nat := 0
  preludeHb : Nat := 0
  attempts : List Attempt := []
  closedBy : String := "FALLBACK"
  kernelMs : Nat := 0
  reflMs : Nat := 0

def LeafResult.render (r : LeafResult) : String :=
  let tries := ",".intercalate (r.attempts.map fun a =>
    s!"{a.name}:{if a.ok then "ok" else "fail"}:{a.ms}ms:{a.heartbeats}hb{a.note}")
  s!"LEAF {r.idx} {r.info} hyps={r.hyps} prelude={r.preludeMs}ms:{r.preludeHb}hb \
    closedBy={r.closedBy} tries=[{tries}] kernel={r.kernelMs}ms refl={r.reflMs}ms"

/-- Run `act` with a fresh heartbeat budget of `k` (in the unit of `maxHeartbeats`); a failure or
a timeout is `false`.  Returns the outcome, the wall-clock milliseconds, the heartbeats spent (in
that unit) and a note. -/
def timed (k : Nat) (act : TacticM Unit) : TacticM (Bool × Nat × Nat × String) := do
  let t₀ ← IO.monoMsNow
  let h₀ ← IO.getNumHeartbeats
  let msgs₀ ← Core.getMessageLog
  let failures ← IO.mkRef (#[] : Array MessageData)
  let errors (l : MessageLog) : Nat := (l.toList.filter (·.severity == .error)).length
  let (ok, note) ← tryCatchRuntimeEx
    (do
      withCurrHeartbeats <| withTheReader Core.Context
        (fun c => { c with maxHeartbeats := k * 1000 }) act
      -- an error a tactic logs instead of throwing is a failure too
      let msgs₁ ← Core.getMessageLog
      if errors msgs₁ > errors msgs₀ then
        let first := (msgs₁.toList.filter (·.severity == .error)).getLast?
        let txt ← match first with
          | some m => m.data.toString
          | none => pure ""
        throwError "logged error: {txt}"
      pure (true, ""))
    (fun e => do
      let msg ← e.toMessageData.toString
      if tamalean.leanLeaves.verbose.get (← getOptions) then
        failures.modify (·.push m!"FAILURE {e.toMessageData}")
      let note := if (msg.splitOn "heartbeat").length > 1 then ":timeout"
        else if (msg.splitOn "recursion").length > 1 then ":recdepth"
        else
          let clean := String.ofList (((msg.toList.take 70)).map fun c =>
            if c == ' ' || c == '\n' then '_' else if c == ',' || c == '[' || c == ']' then ';'
            else c)
          s!":{clean}"
      pure (false, note))
  -- a closer leaves no message behind, whatever its outcome
  Core.setMessageLog msgs₀
  for m in ← failures.get do logInfo m
  let h₁ ← IO.getNumHeartbeats
  let t₁ ← IO.monoMsNow
  return (ok, t₁ - t₀, (h₁ - h₀) / 1000, note)

/-- The kernel evaluates the reflected closer on the literal leaf: the milliseconds, and whether
it closes it. -/
def reflectedCloserMs (sig registry D lit : Expr) : MetaM (Bool × Nat) := do
  let e := mkAppN (mkConst ``checkCloserR) #[sig, registry, D, lit]
  let t₀ ← IO.monoMsNow
  let ok := match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok v => v.isConstOf ``Bool.true
    | .error _ => false
  let t₁ ← IO.monoMsNow
  return (ok, t₁ - t₀)

/-- Add the theorem `name : type := value` with the kernel checking it at once, and return the
milliseconds the check takes. -/
def addTheoremTimed (name : Name) (type value : Expr) : MetaM Nat := do
  let decl := Declaration.thmDecl { name, levelParams := [], type, value }
  let t₀ ← IO.monoMsNow
  withOptions (fun o => Elab.async.set o false) <| addDecl decl
  let t₁ ← IO.monoMsNow
  return t₁ - t₀

/-- **Close one leaf in Lean's context.**  The leaf's statement is closed under the trace and its
hypotheses, so it is proved in an empty local context, as a theorem of its own.  Returns the
proof of the statement and what happened. -/
def closeLeaf (tools : Tools) (cfg : Cfg) (idx : Nat) (info : String)
    (sig registry D R dt lit refsExpr : Expr) (refsStx? : Option Syntax) (fuel : Nat)
    (overEveryTrace : Bool) : TacticM (Expr × LeafResult) := do
  let mut res : LeafResult := { idx, info }
  let (reflOk, reflMs) ← if cfg.measure then reflectedCloserMs sig registry D lit
    else pure (false, 0)
  res := { res with reflMs }
  -- the statement, closed
  let dtTy ← inferType dt
  let stmt ← withLocalDeclD `dt dtTy fun dt' => do
    withLocalDeclD `htr (← mkAppM `Tamalean.Core.GRuleRegistry.DetailedTraces #[registry, dt'])
      fun htr => do
    withLocalDeclD `hfu (← mkAppM `Tamalean.Core.GDetailedTrace.FreshUnique #[dt']) fun hfu => do
      let body ← mkArrow
        (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt', lit])
        (mkConst ``False)
      if overEveryTrace then mkForallFVars #[dt', htr, hfu] body
      else
        withLocalDeclD `hnonredundant
            (← mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R, dt']) fun hn =>
          mkForallFVars #[dt', htr, hfu, hn] body
  if stmt.hasFVar || stmt.hasExprMVar then
    throwError "lean leaves: the statement of leaf {idx} is not closed"
  let m ← mkFreshExprMVarAt {} {} stmt .syntheticOpaque
  let savedGoals ← getGoals
  let n := if overEveryTrace then 3 else 4
  let (_, g) ← m.mvarId!.introNP n
  -- the prelude
  setGoals [g]
  let prelude ← tools.findPrelude cfg.prelude
  -- the oracle's verdict: the first disjunct of the reflected closer that fires
  let first := ((info.splitOn "all=").getD 1 "").splitOn "," |>.headD ""
  let routed := cfg.route && (first == "atomDistinct" || first.startsWith "pattern")
  let (pok, pms, phb, pnote) ← if routed then pure (true, 0, 0, "")
    else timed (cfg.heartbeats * 4) prelude
  res := { res with preludeMs := pms, preludeHb := phb }
  let mut closed := false
  if routed then
    res := { res with closedBy := "FALLBACK(routed)" }
  else if !pok then
    res := { res with closedBy := s!"FALLBACK(prelude-failed{pnote})" }
  else if (← getGoals).isEmpty then
    closed := true
    res := { res with closedBy := "prelude" }
  else
    let realized ← getGoals
    let hyps ← realized.head!.withContext do return (← getLCtx).foldl (fun k _ => k + 1) 0
    res := { res with hyps }
    if cfg.dumps idx then
      logInfo m!"DUMP leaf {idx} ({info})\n{realized.head!}"
    -- the closers
    let mut winner : Option (TacticM Unit) := none
    for name in cfg.closers do
      if winner.isSome && !cfg.tryAll then break
      let tac ← tools.findCloser name
      let s ← saveState
      let (ok, ms, hb, note) ← timed cfg.heartbeats do
        tac
        unless (← getGoals).isEmpty do throwError "goals left"
      res := { res with attempts := res.attempts ++ [{ name, ok, ms, heartbeats := hb, note }] }
      if ok && winner.isNone then
        winner := some tac
        res := { res with closedBy := name }
        if cfg.tryAll then s.restore else closed := true
      else s.restore
    if cfg.tryAll then
      if let some tac := winner then
        tac
        closed := (← getGoals).isEmpty
  setGoals savedGoals
  unless closed do
    if cfg.strict then
      throwError "lean leaves: leaf {idx} ({info}) was not closed in Lean's context: \
        {res.render}"
    -- the reflected closer closes the leaf, as it does in `certify`; a leaf of a plan that was
    -- cut is closed by a search from it
    let m' ← mkFreshExprMVarAt {} {} stmt .syntheticOpaque
    let (fvars, g') ← m'.mvarId!.introNP n
    let reflOk ← if cfg.measure then pure reflOk
      else if routed then pure true
      else pure (← reflectedCloserMs sig registry D lit).1
    if reflOk then
      g'.withContext do
        closeWithPlan g' sig registry (.fvar fvars[0]!) lit fvars[1]! fvars[2]! refsExpr
          (← mkAppOptM ``Plan.close #[some sig, some (mkConst ``Closer.contra)]) overEveryTrace
    else
      let saved ← getGoals
      setGoals [g']
      certifyCurrentLeafCore "certify_leaf" "(the fallback of the experiment)" refsStx? fuel
        (overEveryTrace := overEveryTrace)
      setGoals saved
      res := { res with closedBy := res.closedBy ++ "(search)" }
    let value ← instantiateMVars m'
    let name ← mkAuxDeclName `_leanLeaf
    let kernelMs ← addTheoremTimed name stmt value
    return (mkConst name, { res with kernelMs })
  let value ← instantiateMVars m
  if value.hasExprMVar then
    throwError "lean leaves: the proof of leaf {idx} has unassigned metavariables"
  let name ← mkAuxDeclName `_leanLeaf
  let kernelMs ← addTheoremTimed name stmt value
  return (mkConst name, { res with kernelMs })

/-- **The back half of `certify`, with Lean-context leaves**, on the current interactive leaf
`CtxRealized registry dt ctx → False`. -/
def leanLeavesCurrentLeaf (tools : Tools) (tacticName : String) (cfg : Cfg) (refsStx? : Option Syntax)
    (fuel : Nat) (overEveryTrace : Bool := false) : TacticM Unit := do
  let some mode := Mode.parse cfg.mode
    | throwError "{tacticName}: unknown mode `{cfg.mode}` of the experiment"
  let g ← getMainGoal
  let decl := (← Term.getDeclName?).getD .anonymous
  -- no heartbeat limit on the harness: each prelude and closer has a budget of its own (`timed`)
  let results ← withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <|
      g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let (htr, hfu) ← recoverTraceHyps
    let refsExpr ← elabRefs registry refsStx?
    -- the criteria, their evidence, and the proof that the trace meets them
    let (R, hn) ← if overEveryTrace then
        let R ← mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some registry]
        pure (R, ← mkExpectedTypeHint (mkConst ``True.intro)
          (← mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R, dt]))
      else
        let (R, hn) ← recoverNonRedundantHyp
        pure (R, Expr.fvar hn)
    let ev ← synthInstance (← mkAppM `Tamalean.Core.Refutation.Checker.ReductionEvidence #[R])
    let evs ← synthInstance
      (← mkAppOptM `Tamalean.Core.Refutation.Checker.ReductionEvidenceSound
        #[none, none, some R, some ev])
    let D := mkAppN (mkConst `Tamalean.Core.RedundancyCriteria.checkerData) #[sig, registry, R, ev]
    let pm := mkConst mode.pm
    let lm := mkConst mode.lm
    -- the search, compiled; its plan gets explicit leaves where `pm` does not prune
    let t₀ ← IO.monoMsNow
    let data ← if mode.cuts then
        evalLeaves (← mkAppM ``leavesDataCut #[registry, refsExpr, D, mkNatLit fuel, pm, lm,
          mkApp2 (mkConst ``PlanCut.mk) (mkNatLit mode.suffix) (mkConst mode.drop),
          toExpr (cfg.measure || cfg.route), ctx])
      else
        evalLeaves (← mkAppM ``leavesData
          #[registry, refsExpr, D, mkNatLit fuel, pm, lm, toExpr (cfg.measure || cfg.route), ctx])
    let some planD := data.plan
      | throwError "{tacticName}: {data.report} (the experiment only handles goals `certify` \
          proves by a plan)"
    let t₁ ← IO.monoMsNow
    let sc ← mkSymCtx tacticName sig registry
    let planExpr ← planE sc planD
    let scrut := mkAppN (mkConst ``checkPlanLeavesM)
      #[sig, registry, refsExpr, D, pm, lm, ctx, planExpr]
    -- the open leaves: rebuilt from the compiled walk's data (the kernel compares them with its
    -- own when it checks the proof); else read back from the kernel's evaluation, term by term
    let cTy ← mkAppM ``Constraint #[sig]
    let litLeaves ← match data.ctxs with
      | some ctxs =>
          let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
            (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
          let rules ← IO.mkRef ({} : Std.HashMap Nat Expr)
          let ruleE (i : Nat) : MetaM Expr := do
            if let some e := (← rules.get)[i]? then return e
            let v ← kernelWhnf (← mkAppM ``List.head?
              #[← mkAppM ``List.drop #[mkNatLit i, mkApp2 (mkConst ``GRuleRegistry.rules) sig registry]])
            match_expr v with
            | Option.some _ x => rules.modify (·.insert i x); return x
            | _ => throwError "{tacticName}: rule {i} is not in the registry"
          let timeE (n : Nat) : Expr := mkApp (mkConst ``TimeMetaId.mk) (mkNatLit n)
          let conE : ConD → MetaM Expr
            | .formula f => return mkApp2 (mkConst ``Constraint.formula) sig (← fmlE sc f)
            | .frPremise n s =>
                return mkApp3 (mkConst ``Constraint.frPremise) sig (← patE sc n) (timeE s)
            | .factInState F s =>
                return mkApp3 (mkConst ``Constraint.factInState) sig (← factE sc F) (timeE s)
            | .premiseAt F s =>
                return mkApp3 (mkConst ``Constraint.premiseAt) sig (← factE sc F) (timeE s)
            | .isFresh p =>
                return mkApp2 (mkConst ``Constraint.termCondition) sig
                  (mkApp2 (mkConst ``GTermCondition.isFresh) tsig (← patE sc p))
            | .isConst p =>
                return mkApp2 (mkConst ``Constraint.termCondition) sig
                  (mkApp2 (mkConst ``GTermCondition.isConst) tsig (← patE sc p))
            | .ruleAt i s =>
                return mkApp3 (mkConst ``Constraint.ruleAt) sig (← ruleE i) (timeE s)
            | .conclusionAt F s =>
                return mkApp3 (mkConst ``Constraint.conclusionAt) sig (← factE sc F) (timeE s)
          ctxs.toArray.mapM fun leaf => do mkListLit cTy (← leaf.mapM fun c => (conE c : MetaM Expr))
      | none =>
          let scrutV ← kernelWhnf scrut
          let leavesExpr ← match_expr scrutV with
            | Option.some _ l => pure l
            | Option.none _ => throwError "{tacticName}: the kernel rejects the plan's spine"
            | _ => throwError "{tacticName}: spine evaluation stuck at{indentExpr scrutV}"
          let leaves ← peelList leavesExpr
          (leaves.mapM (literalCtx sig) : MetaM (Array Expr))
    let t₂ ← IO.monoMsNow
    unless litLeaves.size == data.leaves.length do
      throwError "{tacticName}: the kernel collects {litLeaves.size} open leaves and the \
        compiled walk {data.leaves.length}"
    -- every open leaf, in Lean's context
    let mut pfs : Array Expr := #[]
    let mut results : Array LeafResult := #[]
    for lit in litLeaves, info in data.leaves, k in [0:litLeaves.size] do
      let (thm, res) ← closeLeaf tools cfg k info sig registry D R dt lit refsExpr refsStx? fuel
        overEveryTrace
      let pf := if overEveryTrace then mkAppN thm #[dt, .fvar htr, .fvar hfu]
        else mkAppN thm #[dt, .fvar htr, .fvar hfu, hn]
      pfs := pfs.push pf
      results := results.push res
    let t₃ ← IO.monoMsNow
    -- the proof: the spine's check, by `rfl`, and the leaves' proofs
    let ctxTy ← mkAppM ``Ctx #[sig]
    let litList ← mkListLit ctxTy litLeaves.toList
    let some' ← mkAppM ``Option.some #[litList]
    let hchk ← mkExpectedTypeHint (← mkEqRefl some') (← mkEq scrut some')
    let hclosed ← mkMemForall registry dt sig litLeaves pfs
    let hrefs ← sourcesCertificate refsExpr
    let proof := mkAppN (mkConst ``checkPlanLeavesM_sound)
      #[sig, registry, refsExpr, hrefs, R, ev, evs, dt, ← mkValidTrace registry dt htr hfu, hn,
        pm, lm, planExpr, ctx, litList, hchk, hclosed]
    g.assign proof
    let closedLean := results.filter (fun r => !r.closedBy.startsWith "FALLBACK") |>.size
    logInfo m!"LEANLEAVES-BEGIN tactic={tacticName} decl={decl} mode={cfg.mode} \
      prelude={cfg.prelude} closers={",".intercalate cfg.closers}\n\
      LEANLEAVES nodes={data.nodes} \
      searchNodes={if data.report == "" then toString data.nodes else data.report} \
      leaves={results.size} closedInLean={closedLean} \
      fallback={results.size - closedLean} native={data.ctxs.isSome} searchMs={t₁ - t₀} \
      spineElabMs={t₂ - t₁} \
      leavesMs={t₃ - t₂}\n{"\n".intercalate (results.toList.map (·.render))}\nLEANLEAVES-END"
    pure results
  let _ := results
  replaceMainGoal []

end Tamalean.Test.LeanLeaves
