import Tamalean.Examples.WireGuard.Lemmas

/-!
# Experiment: closing the cases of WireGuard's `auth_resp` with `grind` over an opaque trace

**How to run it** (from the root of the worktree; the file is in no library, so no build of the
repository builds it):

    zsh ~/NUS/.tamalean-tools/lakelock.sh lake build Tamalean.Examples.WireGuard.Lemmas
    zsh ~/NUS/.tamalean-tools/lakelock.sh lake lean Experiments/SymmMvp/Leaves.lean

It takes about 25 minutes and writes its tables to `Experiments/SymmMvp/results/`.  It reads the
plan of `auth_resp` back from its proof in `Examples/WireGuard/Lemmas.lean` (the root's plan and
its pieces) and walks it with the checker, compiled, to get the context of every node.  A node is
stated as the obligation the plan checker discharges there, `∀ dt, DetailedTraces dt →
FreshUnique dt → NonRedundant dt → CtxRealized registry dt ctx → False`, and closed with the leaf
tactics of the library (`Leaf.realizeLeaf`, `Leaf.closeRealized`): the node's constraints become
hypotheses over the trace `dt`, whose steps, indices, facts and actions `grind` sees only through
uninterpreted predicates (`RuleAt`, `PremAt`, `ConcAt`, `EdgeAt`, `actionAtIdx`, `NodeAt`), and
the trace's laws are `grind` lemmas with E-matching patterns (`tamalean_leaf`: one rule per step,
one consumer per fresh name, one `KU` log per term, edges unique at both ends, steps before their
successors, the alien-head law of the carrier; the Diffie–Hellman lemma set of the theory).

* `#symm_plan`: today's kernel time for the whole plan, for scale.
* `#symm_leaves`: per closed leaf, the search's time to find its closer (compiled, on the whole
  leaf), today's kernel time for the closer (on the constraints it reads, and on the whole leaf),
  and `grind`'s time and its proof's kernel time, on the constraints the closer reads and, for a
  sample, on the whole leaf; and for nodes right after a source step, the search's time to close
  them, today's kernel time for the plan below them, and `grind` on them.
* `#symm_scale`: for one leaf of each of six closers, the same as the leaf grows from the
  constraints its closer reads to its whole context.
* `#symm_split`: every `splitAtoms` step, with today's kernel time for it and its equation, as the
  source of an instance for `DH.lean`.

Measurement only: the proofs `grind` builds are checked by the kernel and thrown away, nothing
here is used by the library.
-/

open Lean Meta Elab Command Term Tactic
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

set_option Elab.async false

namespace SymmMvp

variable {Sig : GProtocolSignature}

/-! ## The plan, as the checker walks it -/

/-- One node of a plan, at the context the checker reaches it in. -/
structure PNode where
  /-- The indices of the cases taken from the root of the piece. -/
  path : List Nat
  /-- The reduction's tag, or `leaf` / `cut` (a leaf in Lean's context: where a piece is cut). -/
  kind : String
  next : Supply
  ctx : Option (List ConstraintD)
  /-- For a closed leaf, the closer's name and the positions it reads. -/
  closer : Option (String × List Nat)
  /-- The number of plan nodes below and at this node, and whether a cut is among them. -/
  size : Nat
  hasCut : Bool
  /-- Whether a source step (`solveAction`, `solvePremise`) is at or below this node. -/
  hasSource : Bool
  deriving Inhabited

/-- Every node of `plan` at `ctx`, the node before the nodes below it. -/
partial def walk (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (path : List Nat) (next : Supply) (ctx : Ctx Sig) :
    LeafPlan Sig → List PNode
  | .leaf .lean =>
      [{ path := path.reverse, kind := "cut", next, ctx := encodeCtx registry ctx,
         closer := none, size := 1, hasCut := true, hasSource := false }]
  | .leaf (.closer c keep) =>
      [{ path := path.reverse, kind := "leaf", next, ctx := encodeCtx registry ctx,
         closer := some ((reprStr c).replace "Tamalean.Core.Refutation.NamedCloser." "", keep),
         size := 1, hasCut := false, hasSource := false }]
  | .reduce r cases =>
      let below := match checkReductionFromG registry D next ctx r with
        | none => []
        | some ctxs => (ctxs.zip cases).zipIdx.flatMap fun ((c, p), i) =>
            walk registry D (i :: path) c.1 c.2 p
      let direct := below.filter fun n => n.path.length == path.length + 1
      { path := path.reverse, kind := Search.reductionTag r, next,
        ctx := encodeCtx registry ctx, closer := none,
        size := 1 + direct.foldl (fun n d => n + d.size) 0,
        hasCut := direct.any (·.hasCut),
        hasSource := (match r with | .solveAction .. | .solvePremise .. => true | _ => false)
          || direct.any (·.hasSource) } :: below

/-- `walk` from the root of a piece. -/
def walkFrom (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) (plan : LeafPlan Sig) :
    List PNode :=
  walk registry D [] next ctx plan

end SymmMvp

unsafe def SymmMvp.evalNodesImpl (e : Expr) : MetaM (List SymmMvp.PNode) := do
  evalExpr (List SymmMvp.PNode) (← mkAppM ``List #[mkConst ``SymmMvp.PNode]) e
@[implemented_by SymmMvp.evalNodesImpl]
def SymmMvp.evalNodes (_e : Expr) : MetaM (List SymmMvp.PNode) := return []

unsafe def SymmMvp.evalSupplyImpl (e : Expr) : MetaM Supply :=
  evalExpr Supply (mkConst ``Supply) e
@[implemented_by SymmMvp.evalSupplyImpl]
def SymmMvp.evalSupply (_e : Expr) : MetaM Supply := return default

namespace SymmMvp

/-! ## The pieces of a proof's plan -/

/-- A piece of a plan: the arguments of `checkLeafPlanFrom` it is checked with. -/
structure Piece where
  sig : Expr
  registry : Expr
  E : Expr
  D : Expr
  next : Expr
  ctx : Expr
  plan : Expr

/-- Every plan check in the proof of `thm`: the root's (`checkLeafPlan`) and those of the
auxiliary theorems it uses for the pieces of its plan (`checkLeafPlanFrom`, `_kernel_piece`). -/
partial def piecesOf (thm : Name) : MetaM (Array Piece) := do
  let env ← getEnv
  let some ci := env.find? thm | throwError "no {thm}"
  let some v := ci.value? (allowOpaque := true) | throwError "{thm} has no value"
  let mut cands : Array Expr := #[]
  if let some e := v.find? (·.isAppOfArity ``checkLeafPlan 6) then cands := cands.push e
  -- the piece theorems, and the piece theorems their proofs use
  let mut todo := v.getUsedConstants.toList
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !((c.toString.splitOn "_kernel_piece").length > 1) then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    if let some e := ci.type.find? (·.isAppOfArity ``checkLeafPlanFrom 7) then
      cands := cands.push e
    if let some w := ci.value? (allowOpaque := true) then
      todo := todo ++ w.getUsedConstants.toList
  let mut out : Array Piece := #[]
  let mut hashes : Std.HashSet UInt64 := {}
  for a in cands do
    if a.hasLooseBVars || a.hasFVar || hashes.contains a.hash then continue
    hashes := hashes.insert a.hash
    let args := a.getAppArgs
    if a.isAppOfArity ``checkLeafPlan 6 then
      let s ← evalSupply (mkApp2 (mkConst ``Supply.ofCtx) args[0]! args[4]!)
      let next := mkApp2 (mkConst ``Supply.mk) (mkNatLit s.term) (mkNatLit s.slot)
      out := out.push ⟨args[0]!, args[1]!, args[2]!, args[3]!, next, args[4]!, args[5]!⟩
    else
      out := out.push ⟨args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!⟩
  return out

/-- The elements of a literal list. -/
partial def listElems (e : Expr) (acc : Array Expr := #[]) : MetaM (Array Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.cons 3 then listElems e.appArg! (acc.push e.appFn!.appArg!)
  else if e.isAppOfArity ``List.nil 1 then return acc
  else throwError "not a literal list:{indentExpr e}"

/-- The sub-plan of the literal plan `plan` at `path`. -/
def planAt (plan : Expr) : List Nat → MetaM Expr
  | [] => return plan
  | i :: rest => do
      let p ← whnfR plan
      unless p.isAppOfArity ``LeafPlan.reduce 3 do throwError "not a literal reduction"
      let cases ← listElems p.appArg!
      let some c := cases[i]? | throwError "no case {i}"
      planAt c rest

/-! ## Timing the kernel -/

/-- The kernel's time to check `ty` proved by `val` as a theorem, in microseconds, the best of
`reps` runs, without adding it, and without a heartbeat bound: a measurement, not a proof. -/
def kernelTimed (ty val : Expr) (reps : Nat := 1) : MetaM (Bool × Nat) := do
  let env ← getEnv
  let mut best := 1000000000000
  let mut oks := true
  for _ in [0:reps] do
    let nm ← mkFreshUserName `symmTmp
    let tv : TheoremVal := { name := nm, levelParams := [], type := ty, value := val, all := [nm] }
    let decl := Declaration.thmDecl tv
    let t₀ ← IO.monoNanosNow
    let r := (env.toKernelEnv).addDeclCore 0 100000 decl none
    let t₁ ← IO.monoNanosNow
    oks := oks && (match r with | .ok _ => true | .error _ => false)
    best := min best ((t₁ - t₀) / 1000)
  return (oks, best)

/-- Today's kernel time for a node: `e = rhs` by `rfl`, with `e` what the plan checker evaluates
there. -/
def todayTimed (e rhs : Expr) : MetaM (Bool × Nat) := do
  kernelTimed (← mkEq e rhs) (← mkEqRefl e)

/-! ## A node in Lean's context -/

/-- What `grind` did on one node. -/
structure Outcome where
  closedBy : String
  prelude : Nat
  closer : Nat
  heartbeats : Nat
  kernel : Nat
  /-- The hypotheses of the realized node (propositions), and those its proof mentions. -/
  hyps : Nat
  used : Nat
  failure : String := ""

/-- The obligation of the node with literal context `lit`, under the trace hypotheses of the
statement (`dtTy`, `registry`, `R`): `∀ dt, DetailedTraces dt → FreshUnique dt →
NonRedundant dt → CtxRealized registry dt lit → False`. -/
def obligation (dtTy registry R lit : Expr) : MetaM Expr := do
  withLocalDeclD `dt dtTy fun dt => do
  withLocalDeclD `htr (← mkAppM `Tamalean.Core.GRuleRegistry.DetailedTraces #[registry, dt])
      fun htr => do
  withLocalDeclD `hfu (← mkAppM `Tamalean.Core.GDetailedTrace.FreshUnique #[dt]) fun hfu => do
  withLocalDeclD `hnonredundant
      (← mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R, dt]) fun hn => do
    let body ← mkArrow
      (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt, lit])
      (mkConst ``False)
    mkForallFVars #[dt, htr, hfu, hn] body

/-- `grind` with larger limits than the leaf tactics pin, for a node they do not close: whether
the limits or the lemmas stop it. -/
def bigGrind (extra : Array String) : MetaM (TSyntax `tactic) := do
  let params ← (#["tamalean_leaf"] ++ extra).mapM fun a =>
    `(Lean.Parser.Tactic.grindParam| $(mkIdent (Name.mkSimple a)):ident)
  `(tactic| grind -abstractProof (splits := 32) (ematch := 20) (gen := 32) (instances := 20000)
      only [$params,*])

/-- Realize the obligation `stmt` and close it with `omega`, then `grind` (the leaf tactics, or
`bigGrind` with `big`); on success, the kernel's time to check the theorem. -/
def closeTimed (cache : Leaf.Cache) (stmt : Expr) (big : Bool := false) : TacticM Outcome :=
    withCurrHeartbeats do
  let m ← mkFreshExprMVarAt {} {} stmt .syntheticOpaque
  let (_, lg) ← m.mvarId!.introNP 4
  let t₀ ← IO.monoNanosNow
  let realized ← withTheReader Core.Context
    (fun c => { c with maxRecDepth := Leaf.leafRecDepth }) (Leaf.realizeLeaf cache lg)
  let t₁ ← IO.monoNanosNow
  let props ← realized.withContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      return if ← isProp d.type then acc.push d.fvarId else acc
  let h₀ ← IO.getNumHeartbeats
  let r ← withTheReader Core.Context (fun c => { c with maxRecDepth := Leaf.leafRecDepth }) do
    if big then
      let s ← saveState
      let tac ← bigGrind (← Leaf.closerAttrs cache false)
      let ok ← tryCatchRuntimeEx
        (do setGoals [realized]
            withCurrHeartbeats <| withTheReader Core.Context
              (fun c => { c with maxHeartbeats := 10 * Leaf.leafHeartbeats * 1000 }) (evalTactic tac)
            pure (← getGoals).isEmpty)
        (fun _ => pure false)
      if ok then pure (Except.ok "bigGrind") else do s.restore; pure (.error m!"bigGrind failed")
    else Leaf.closeRealized realized (← Leaf.closerAttrs cache false)
  let hb := (← IO.getNumHeartbeats) - h₀
  let t₂ ← IO.monoNanosNow
  match r with
  | .error msg =>
      let s := (← msg.toString).replace "\n" " " |>.replace "\t" " "
      return { closedBy := "failed", prelude := (t₁ - t₀) / 1000, closer := (t₂ - t₁) / 1000,
               heartbeats := hb / 1000, kernel := 0, hyps := props.size, used := 0,
               failure := String.ofList (s.toList.take 200) }
  | .ok by_ =>
      let pf ← instantiateMVars (mkMVar realized)
      let used := (props.filter pf.containsFVar).size
      let value ← instantiateMVars m
      let (ok, us) ← kernelTimed stmt value
      return { closedBy := if ok then by_ else by_ ++ "!kernel", prelude := (t₁ - t₀) / 1000,
               closer := (t₂ - t₁) / 1000, heartbeats := hb / 1000, kernel := us,
               hyps := props.size, used }

/-! ## Our search's side, compiled -/

/-- The search's time to find what closes the leaf `ctx` (`Search.leafHint`: the closers in its
order, on the whole context, until one fires), in microseconds, and the closer. -/
def timeHint (registry : GRuleRegistry Sig) [RegistryEvidence registry] (D : CriteriaData Sig)
    (ctx : Ctx Sig) : IO (Nat × String) := do
  let t₀ ← IO.monoNanosNow
  let h := if t₀ == 0 then none else Search.leafHint registry D ctx
  let s := match h with
    | some (_, c) => (reprStr c).replace "Tamalean.Core.Refutation.NamedCloser." ""
    | none => "none"
  let t₁ ← IO.monoNanosNow
  return ((t₁ - t₀) / 1000, s)

/-- The search's time to close the node `ctx` at once (`Search.closingPlan?`: the leaf closer,
or else the closing suffix of merges and collisions), in microseconds, and whether it does. -/
def timeClosing (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : IO (Nat × Bool) := do
  let t₀ ← IO.monoNanosNow
  let p := if t₀ == 0 then none else Search.closingPlan? registry D next ctx
  let b := p.isSome
  let t₁ ← IO.monoNanosNow
  return ((t₁ - t₀) / 1000, b)

/-- The search's time to close the node `ctx` by a plan of its own, from that node, with fuel
`fuel` (`Search.synthPlanE`), in microseconds, and whether it does. -/
def timeSearch (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : IO (Nat × Bool) := do
  let t₀ ← IO.monoNanosNow
  let p := if t₀ == 0 then false else (Search.synthPlanE registry D fuel ctx).toOption.isSome
  let t₁ ← IO.monoNanosNow
  return ((t₁ - t₀) / 1000, p)

end SymmMvp

unsafe def SymmMvp.evalIONatStrImpl (e : Expr) : MetaM (Nat × String) := do
  let act ← evalExpr (IO (Nat × String)) (← mkAppM ``IO #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``String]]) e
  act
@[implemented_by SymmMvp.evalIONatStrImpl]
def SymmMvp.evalIONatStr (_e : Expr) : MetaM (Nat × String) := return (0, "")

unsafe def SymmMvp.evalIONatBoolImpl (e : Expr) : MetaM (Nat × Bool) := do
  let act ← evalExpr (IO (Nat × Bool)) (← mkAppM ``IO #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Bool]]) e
  act
@[implemented_by SymmMvp.evalIONatBoolImpl]
def SymmMvp.evalIONatBool (_e : Expr) : MetaM (Nat × Bool) := return (0, false)

namespace SymmMvp

/-! ## The command -/

/-- One row of the table. -/
def rowText (pi : Nat) (n : PNode) (part : String) (search : Nat × String)
    (todayKept todayWhole : Bool × Nat) (kept : Nat) (o : Outcome) : String :=
  let cs := match n.closer with
    | some (c, _) => c
    | none => s!"{n.size} nodes"
  s!"{pi}\t{n.path}\t{n.kind}\t{cs}\t{(n.ctx.map (·.length)).getD 0}\t{kept}\t{search.1}\t\
    {search.2}\t{todayKept.1}\t{todayKept.2}\t{todayWhole.1}\t{todayWhole.2}\t{part}\t\
    {o.closedBy}\t{o.prelude}\t{o.closer}\t{o.heartbeats}\t{o.kernel}\t{o.hyps}\t{o.used}\t\
    {o.failure}"

def header : String :=
  "piece\tpath\tkind\tcloser\tctx\tkept\tsearch_us\tsearch_found\ttoday_kept_ok\ttoday_kept_us\t\
  today_whole_ok\ttoday_whole_us\tpart\tgrind\tprelude_us\tgrind_us\theartbeats_k\tkernel_us\t\
  hyps\tused\tfailure"

/-- The rows of one leaf: the search's time to find its closer, today's kernel time for the
closer on the constraints it reads and on the whole leaf, and the leaf in Lean's context on the
constraints the closer reads (and on the whole leaf with `whole`, once with the pinned limits and
once with `bigGrind`). -/
def leafRows (cache : Leaf.Cache) (dtTy R : Expr) (pc : Piece) (pi : Nat) (n : PNode)
    (whole big : Bool) : TacticM (Array String × (Bool × Nat)) := withCurrHeartbeats do
  let some (_, keep) := n.closer | return (#[], (false, 0))
  let some cs := n.ctx | return (#[], (false, 0))
  let lit := fun (cs : List ConstraintD) => ctxLiteral "symm" pc.sig pc.registry cs
  let leafE ← whnfR (← planAt pc.plan n.path)
  let hint ← whnfR leafE.appArg!
  let closerE := hint.appFn!.appArg!
  let kept := keep.filterMap (cs[·]?)
  let keptLit ← lit kept
  let wholeLit ← lit cs
  let chk := fun (l : Expr) => mkAppN (mkConst ``NamedCloser.check)
    #[pc.sig, pc.registry, pc.E, pc.D, l, closerE]
  let todayKept ← todayTimed (chk keptLit) (mkConst ``Bool.true)
  let todayWhole ← todayTimed (chk wholeLit) (mkConst ``Bool.true)
  let search ← evalIONatStr (mkAppN (mkConst ``SymmMvp.timeHint)
    #[pc.sig, pc.registry, pc.E, pc.D, wholeLit])
  let mut rows := #[]
  let o ← closeTimed cache (← obligation dtTy pc.registry R keptLit)
  rows := rows.push (rowText pi n "kept" search todayKept todayWhole kept.length o)
  if whole then
    let o ← closeTimed cache (← obligation dtTy pc.registry R wholeLit)
    rows := rows.push (rowText pi n "whole" search todayKept todayWhole kept.length o)
    if o.closedBy == "failed" && big then
      let o ← closeTimed cache (← obligation dtTy pc.registry R wholeLit) (big := true)
      rows := rows.push (rowText pi n "wholeBig" search todayKept todayWhole kept.length o)
  return (rows, todayKept)

/-- The row of a node after a source step: the search's time to close it at once
(`closingPlan?`), today's kernel time for the plan below it, and the node in Lean's context. -/
def nodeRow (cache : Leaf.Cache) (dtTy R : Expr) (pc : Piece) (pi : Nat) (n : PNode)
    (big : Bool) : TacticM String := withCurrHeartbeats do
  let some cs := n.ctx | return ""
  let cTy := mkApp (mkConst ``Constraint) pc.sig
  let aLit ← ctxLiteral "symm" pc.sig pc.registry cs
  let sub ← planAt pc.plan n.path
  let nextE := mkApp2 (mkConst ``Supply.mk) (mkNatLit n.next.term) (mkNatLit n.next.slot)
  let chk := mkAppN (mkConst ``checkLeafPlanFrom) #[pc.sig, pc.registry, pc.E, pc.D, nextE, aLit, sub]
  let ctxTy := mkApp (mkConst ``List [0]) cTy
  let rhs := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) ctxTy)
    (mkApp (mkConst ``List.nil [0]) ctxTy)
  let today ← todayTimed chk rhs
  let (us, found) ← evalIONatBool (mkAppN (mkConst ``SymmMvp.timeClosing)
    #[pc.sig, pc.registry, pc.E, pc.D, nextE, aLit])
  let (us, found) ← if found then pure (us, found) else do
    let (us', f') ← evalIONatBool (mkAppN (mkConst ``SymmMvp.timeSearch)
      #[pc.sig, pc.registry, pc.E, pc.D, mkNatLit 12, aLit])
    pure (us + us', f')
  let o ← closeTimed cache (← obligation dtTy pc.registry R aLit)
  let row := rowText pi n "afterSource" (us, if found then "closed" else "none") today
    (false, 0) 0 o
  if o.closedBy == "failed" && big then
    let o ← closeTimed cache (← obligation dtTy pc.registry R aLit) (big := true)
    return row ++ "\n" ++ rowText pi n "afterSourceBig" (us, if found then "closed" else "none")
      today (false, 0) 0 o
  return row

/-- `#symm_leaves thm "file" keptAll wholePer bigPer afterSource afterMax`: for every closed leaf
of the plan of `thm` (with `keptAll` 1; with 0 only those of the next clause), one row
(`leafRows`); the first `wholePer` leaves of each closer on their whole
context too (the first `bigPer` of them with `bigGrind` where the pinned limits fail); the first
`afterSource` nodes right after a source step whose plan below has at most `afterMax` nodes, no
source step and no cut (`nodeRow`); then the kernel's time for every leaf's closer in one
declaration. -/
elab "#symm_leaves " id:ident file:str keptAll:num wholePer:num bigPer:num afterSource:num
    afterMax:num : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
  let ty ← exposeStatement (← getConstInfo thm).type
  let goal ← mkFreshExprSyntheticOpaqueMVar ty
  let h ← IO.FS.Handle.mk file.getString .write
  let out := fun (s : String) => do h.putStrLn s; h.flush
  out header
  -- a measurement, not a proof: no bound on the command as a whole (the leaf tactics' attempts
  -- keep the budget they pin, `Leaf.leafHeartbeats`)
  discard <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <|
      Tactic.run goal.mvarId! do
    enterSeed "certify"
    let g ← getMainGoal
    g.withContext do
    let (_, _, dt, _) ← parseInteractiveGoal g
    let dtTy ← inferType dt
    let R := (← recoverNonRedundantHyp).1
    let pieces ← withCurrHeartbeats <| piecesOf thm
    let cache ← Leaf.Cache.new
    let mut leaves := 0
    let mut after := 0
    let mut keptChecks : Array Expr := #[]
    let mut todaySum := 0
    let mut wholeSeen : Std.HashMap String Nat := {}
    for pc in pieces, pi in [0:pieces.size] do
      let nodes := (← withCurrHeartbeats <| evalNodes (mkAppN (mkConst ``SymmMvp.walkFrom)
        #[pc.sig, pc.registry, pc.E, pc.D, pc.next, pc.ctx, pc.plan])).toArray
      let byPath : Std.HashMap (List Nat) PNode :=
        nodes.foldl (fun m n => m.insert n.path n) {}
      for n in nodes do
        if let some (c, _) := n.closer then
          let seen := wholeSeen.getD c 0
          wholeSeen := wholeSeen.insert c (seen + 1)
          if keptAll.getNat == 0 && seen ≥ wholePer.getNat then continue
          let (rows, today) ← leafRows cache dtTy R pc pi n (seen < wholePer.getNat)
            (seen < bigPer.getNat)
          for r in rows do out r
          leaves := leaves + 1
          todaySum := todaySum + today.2
          -- the leaf's closer on the constraints it reads, for the one declaration below
          let some (_, keep) := n.closer | continue
          let some cs := n.ctx | continue
          let keptLit ← withCurrHeartbeats <|
            ctxLiteral "symm" pc.sig pc.registry (keep.filterMap (cs[·]?))
          let leafE ← withCurrHeartbeats <| do whnfR (← planAt pc.plan n.path)
          let hint ← withCurrHeartbeats <| whnfR leafE.appArg!
          keptChecks := keptChecks.push (← withCurrHeartbeats <| mkEq (mkAppN (mkConst ``NamedCloser.check)
            #[pc.sig, pc.registry, pc.E, pc.D, keptLit, hint.appFn!.appArg!]) (mkConst ``Bool.true))
        else if after < afterSource.getNat && !n.path.isEmpty && !n.hasCut && !n.hasSource
            && n.size ≤ afterMax.getNat then
          let some parent := byPath[n.path.dropLast]? | continue
          unless parent.kind == "solveAction" || parent.kind == "solvePremise" do continue
          after := after + 1
          out (← nodeRow cache dtTy R pc pi n (after ≤ bigPer.getNat))
    -- every leaf's closer in one declaration: what the plan's check pays for them together
    let (ok, us) ← withCurrHeartbeats do
      let mut ty := Lean.mkConst ``True
      let mut pf := Lean.mkConst ``True.intro
      for e in keptChecks.reverse do
        let lhs := e.appFn!.appArg!
        pf := mkApp4 (Lean.mkConst ``And.intro) e ty (← mkEqRefl lhs) pf
        ty := mkApp2 (Lean.mkConst ``And) e ty
      kernelTimed ty pf
    out s!"# {leaves} leaves; their closers in one declaration: {ok} {us} us; one declaration each: {todaySum} us"
    logInfo m!"{pieces.size} pieces, {leaves} leaves, {after} nodes after a source step"
  return

/-! ## Today's whole check, for scale -/

/-- `#symm_plan thm`: the kernel's time to check `thm` again, and each of the piece theorems its
proof uses (`_kernel_piece`): what the kernel spends on the whole plan today. -/
elab "#symm_plan " id:ident : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM do
  let env ← getEnv
  let some ci := env.find? thm | throwError "no {thm}"
  let some v := ci.value? (allowOpaque := true) | throwError "no value"
  let mut names : Array Name := #[thm]
  let mut todo := v.getUsedConstants.toList
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c || !((c.toString.splitOn "_kernel_piece").length > 1) then continue
    seen := seen.insert c
    names := names.push c
    if let some w := (env.find? c).bind (·.value? (allowOpaque := true)) then
      todo := todo ++ w.getUsedConstants.toList
  let mut total := 0
  let mut parts := #[]
  for n in names do
    let some c := env.find? n | continue
    let some w := c.value? (allowOpaque := true) | continue
    let (ok, us) ← kernelTimed c.type w
    total := total + us
    parts := parts.push s!"{ok} {us / 1000} ms"
  logInfo m!"{thm}: the kernel checks its proof and its {names.size - 1} pieces again in \
    {total / 1000} ms: {parts}"

/-! ## How the two sides scale with the context -/

/-- `#symm_scale thm "file"`: for the first leaf of each of a few closers, the leaf's context cut
down to the constraints its closer reads and the first `k` others, for growing `k`: the search's
time to find the closer there, today's kernel time for the closer there, and `grind`'s. -/
elab "#symm_scale " id:ident file:str : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let ty ← exposeStatement (← getConstInfo thm).type
  let goal ← mkFreshExprSyntheticOpaqueMVar ty
  let h ← IO.FS.Handle.mk file.getString .write
  let out := fun (s : String) => do h.putStrLn s; h.flush
  out "closer\tpath\tctx\textra\tsize\tsearch_us\tsearch_found\ttoday_us\tgrind\tbuild_us\tkernel_us\thyps\tused"
  discard <| Tactic.run goal.mvarId! do
    enterSeed "certify"
    let g ← getMainGoal
    g.withContext do
    let (_, _, dt, _) ← parseInteractiveGoal g
    let dtTy ← inferType dt
    let R := (← recoverNonRedundantHyp).1
    let pieces ← piecesOf thm
    let cache ← Leaf.Cache.new
    let mut todo := ["freshTwice", "timeGuard", "clashEquation", "openContra", "atomDistinct",
      "irreducibleHead"]
    for pc in pieces do
      let nodes := (← evalNodes (mkAppN (mkConst ``SymmMvp.walkFrom)
        #[pc.sig, pc.registry, pc.E, pc.D, pc.next, pc.ctx, pc.plan])).toArray
      for n in nodes do
        let some (c, keep) := n.closer | continue
        unless todo.contains c do continue
        todo := todo.erase c
        let some cs := n.ctx | continue
        let leafE ← whnfR (← planAt pc.plan n.path)
        let hint ← whnfR leafE.appArg!
        let closerE := hint.appFn!.appArg!
        let others := (List.range cs.length).filter (!keep.contains ·)
        for k in [0, 10, 25, 50, 100, 200, 400] do
          if k > others.length + 9 then continue
          let pos := (keep ++ others.take k).mergeSort (· ≤ ·)
          let sub := pos.filterMap (cs[·]?)
          let lit ← ctxLiteral "symm" pc.sig pc.registry sub
          let chk := mkAppN (mkConst ``NamedCloser.check) #[pc.sig, pc.registry, pc.E, pc.D, lit, closerE]
          let today ← todayTimed chk (mkConst ``Bool.true)
          let search ← evalIONatStr (mkAppN (mkConst ``SymmMvp.timeHint)
            #[pc.sig, pc.registry, pc.E, pc.D, lit])
          let o ← closeTimed cache (← obligation dtTy pc.registry R lit)
          out s!"{c}\t{n.path}\t{cs.length}\t{min k others.length}\t{sub.length}\t{search.1}\t{search.2}\t\
            {today.2}\t{o.closedBy}\t{o.prelude + o.closer}\t{o.kernel}\t{o.hyps}\t{o.used}"
  return

/-! ## The `splitAtoms` steps of a plan, for `DH.lean` -/

/-- What a `splitAtoms` step compares, after the definitions of its context: the two sides, their
metavariables (nonces), how many identifications of them there are, and those that fit. -/
structure SplitD where
  text : String
  l : PatD
  r : PatD
  metas : List Nat
  nAssign : Nat
  kept : List (List (Nat × Nat))
  funNames : List String
  deriving Inhabited

def splitInfo (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Reduction Sig → Option SplitD
  | .splitAtoms l r => do
      let T := registry.theory
      let defs := ctxDefs T ctx
      let n := defs.length + 1
      let l' := resolveN defs n l
      let r' := resolveN defs n r
      let ms := eqMetas l' r'
      let fresh := freshMetasR defs n ctx.expand
      let kept := (fittingAssignments T defs n (negEqs ctx) fresh l' r').getD []
      let lD ← encPat Sig l'
      let rD ← encPat Sig r'
      some { text := s!"{l'} = {r'}", l := lD, r := rD, metas := ms.map (·.val),
             nAssign := (assignments ms).length,
             kept := kept.map (·.map fun p => (p.1.val, p.2.val)),
             funNames := Sig.funSymbols.map Sig.funName }
  | _ => none

/-- Today's `splitAtoms` step, its cases digested to a number (so that the kernel computes them
all). -/
def stepDigest (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Nat :=
  match checkSplitAtomsReduction registry next ctx l r with
  | some cs => cs.foldl (fun n c => n + 1 + c.1.term + c.1.slot + c.2.length) 0
  | none => 0

/-- The identifications that fit, on the step's resolved equation and context data (all given as
literals): the part of the step that compares terms modulo the theory. -/
def fitDigest (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (l r : Sig.GTermPattern) : Nat :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  let n := defs.length + 1
  match fittingAssignments T defs n (negEqs ctx) (freshMetasR defs n ctx.expand)
      (resolveN defs n l) (resolveN defs n r) with
  | some As => As.foldl (fun k A => k + 1 + A.length) 0
  | none => 0

/-- The comparisons alone: for each pair the equation splits into, its fitting identifications
(`pairFits`), on the resolved sides given as literals. -/
def pairsDigest (registry : GRuleRegistry Sig) (l r : Sig.GTermPattern) : Nat :=
  match argwisePairs registry.theory.argwise l r with
  | some ps => (ps.map (pairFits registry.theory)).foldl (fun k g => k + 1 + g.2.length) 0
  | none => 0

end SymmMvp

unsafe def SymmMvp.evalSplitImpl (e : Expr) : MetaM (Option SymmMvp.SplitD) := do
  evalExpr (Option SymmMvp.SplitD) (← mkAppM ``Option #[mkConst ``SymmMvp.SplitD]) e
@[implemented_by SymmMvp.evalSplitImpl]
def SymmMvp.evalSplit (_e : Expr) : MetaM (Option SymmMvp.SplitD) := return none

namespace SymmMvp

/-- A pattern as the source text of a `DH.Pat`, the function symbols by name. -/
partial def patSrc (names : List String) : PatD → String
  | .metaVar n => s!"(.v {n})"
  | .fresh n => s!"(.n {n})"
  | .const s => s!"(.c \"{s}\")"
  | .func f args =>
      s!"(.f \"{names.getD f "?"}\" [{", ".intercalate (args.map (patSrc names))}])"

/-- `#symm_split thm "file"`: every `splitAtoms` step of the plan of `thm`, with today's kernel
time for the step and for its comparisons, and its resolved equation as the source of a
`DH.Pat` instance. -/
elab "#symm_split " id:ident file:str : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftTermElabM <| withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
  let h ← IO.FS.Handle.mk file.getString .write
  let out := fun (s : String) => do h.putStrLn s; h.flush
  let pieces ← withCurrHeartbeats <| piecesOf thm
  let mut k := 0
  for pc in pieces, pi in [0:pieces.size] do
    let nodes := (← withCurrHeartbeats <| evalNodes (mkAppN (mkConst ``SymmMvp.walkFrom)
      #[pc.sig, pc.registry, pc.E, pc.D, pc.next, pc.ctx, pc.plan])).toArray
    for n in nodes do
      unless n.kind == "splitAtoms" do continue
      let some cs := n.ctx | continue
      let lit ← ctxLiteral "symm" pc.sig pc.registry cs
      let p ← whnfR (← planAt pc.plan n.path)
      let rE := p.appFn!.appArg!
      let rE' ← whnfR rE
      let lE := rE'.appFn!.appArg!
      let rhsE := rE'.appArg!
      let some d ← evalSplit (mkAppN (mkConst ``SymmMvp.splitInfo) #[pc.sig, pc.registry, lit, rE])
        | out s!"# {pi} {n.path}: no split info"
      let nextE := mkApp2 (mkConst ``Supply.mk) (mkNatLit n.next.term) (mkNatLit n.next.slot)
      let stepE := mkAppN (mkConst ``SymmMvp.stepDigest) #[pc.sig, pc.registry, nextE, lit, lE, rhsE]
      let fitE := mkAppN (mkConst ``SymmMvp.fitDigest) #[pc.sig, pc.registry, lit, lE, rhsE]
      let sc ← mkSymCtx "symm" pc.sig pc.registry
      let pairsE := mkAppN (mkConst ``SymmMvp.pairsDigest) #[pc.sig, pc.registry,
        ← patE sc d.l, ← patE sc d.r]
      let mut times := #[]
      for e in [stepE, fitE, pairsE] do
        let v ← unsafe evalExpr Nat (mkConst ``Nat) e
        times := times.push (← kernelTimed (← mkEq e (mkNatLit v)) (← mkEqRefl e))
      out s!"STEP\t{k}\t{pi}\t{n.path}\t{cs.length}\tmetas={d.metas}\tassignments={d.nAssign}\t\
        kept={d.kept.length}\tstep_us={times[0]!.2}\tfit_us={times[1]!.2}\tpairs_us={times[2]!.2}\t\
        ok={times.all (·.1)}"
      out s!"TEXT\t{k}\t{d.text}"
      out s!"PAT\t{k}\t({patSrc d.funNames d.l}, {patSrc d.funNames d.r}, {d.metas}, {d.kept})"
      k := k + 1
  logInfo m!"{k} splitAtoms steps"

end SymmMvp

#symm_plan Tamalean.Examples.WireGuard.Proofs.auth_resp
-- every closed leaf, on the constraints its closer reads
#symm_leaves Tamalean.Examples.WireGuard.Proofs.auth_resp
  "Experiments/SymmMvp/results/leaves-auth_resp.tsv" 1 0 0 0 0
-- two leaves of each closer on their whole context, and eight nodes after a source step
#symm_leaves Tamalean.Examples.WireGuard.Proofs.auth_resp
  "Experiments/SymmMvp/results/leaves-sample-auth_resp.tsv" 0 2 1 8 8
#symm_scale Tamalean.Examples.WireGuard.Proofs.auth_resp
  "Experiments/SymmMvp/results/scale-auth_resp.tsv"
#symm_split Tamalean.Examples.WireGuard.Proofs.auth_resp
  "Experiments/SymmMvp/results/split-auth_resp.txt"
