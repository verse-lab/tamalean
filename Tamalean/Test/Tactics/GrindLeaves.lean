module

public import Tamalean.Core
meta import Tamalean.Core

/-!
# Every leaf of `certify`'s plans, closed in Lean's context: the harness

`#grind_leaves certify [thm₁, …] certify_all_traces [thm₁', …]` takes lemmas a file proves by
`certify` (and by `certify_all_traces`), and for each of them:

* enters its statement as `certify` does (`refute_enter`, or the entry over every trace) and seeds
  the registry's default lemmas;
* runs `certify`'s search, compiled, and gives its plan an explicit leaf for every case as
  `certify` does (`Search.leafPlanLeaves`, `Search.leafPlanOf`): every leaf, those the search's
  oracle sends to Lean's context and those it sends to a reflected closer (`Search.leafHint`);
* states each leaf as a theorem of its own, `∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
  [R.NonRedundant dt →] CtxRealized registry dt leaf → False`, and proves it with the leaf
  tactics alone (`Leaf.realizeLeaf`, then `Leaf.closeRealized`: `omega`, then `grind` with the
  translation lemmas and the lemma sets of the registry's theory, on a leaf of a group conflict
  with its lemmas on degrees, `Leaf.withGroupFacts`): no reflected closer is involved.  The
  kernel checks each theorem when it is added, and the harness checks that it depends on no axiom
  but `propext`, `Classical.choice` and `Quot.sound`.

So it tests the lemma set and the oracle together: a leaf the oracle sends to Lean's context and
the tactics do not close is what makes `certify` fail, unless a reflected closer judged it closed,
which `certify` then falls back to (`Search.LeafPlanData.fallBack`); the harness names the first
kind (`NOT CLOSED`) and the second (`by the fallback`), each with its closer.  A leaf the oracle
sends to a reflected closer is tried too, and named with that closer, and with `closed` when the
tactics close it all the same (the oracle is conservative there).  The files that use it pin that
log.  The lemmas themselves are not proved again: their files prove them by
`certify`.  The leaves come out of the search as data (`Checker.ConstraintD`) and are rebuilt
as literal terms here (`ctxLiteral`), as `certify` rebuilds them.

Three options are for measurements: `tamalean.test.grindLeaves.timing` logs, for each leaf, its
size and what its realization, its closer (with the heartbeats it spent) and the kernel's check
of its theorem took; `tamalean.test.grindLeaves.small` runs `grind` under smaller limits than the
leaf tactics pin; `tamalean.test.grindLeaves.fuel` sets the search's fuel, for a lemma
`certify n` proves.
-/

@[expose] public section

/-- Log, for every leaf `#grind_leaves` proves, what its realization, its closer and the kernel's
check took. -/
meta register_option tamalean.test.grindLeaves.timing : Bool := {
  defValue := false
  descr := "`#grind_leaves` logs the time of every leaf's realization, closer and kernel check"
}

/-- Close the leaves with `grind` under smaller limits than the leaf tactics pin (`splits` 2,
`ematch` 2, `gen` 4, `instances` 200), after `omega`: how much the pinned limits matter. -/
meta register_option tamalean.test.grindLeaves.small : Bool := {
  defValue := false
  descr := "`#grind_leaves` closes the leaves with `grind` under smaller limits (measurements)"
}

/-- The fuel of the search `#grind_leaves` runs (`certify`'s default, 26, unless set): a lemma
that `certify n` proves needs `n`. -/
meta register_option tamalean.test.grindLeaves.fuel : Nat := {
  defValue := 26
  descr := "the fuel of the search `#grind_leaves` runs"
}

namespace Tamalean.Test.Tactics.GrindLeaves

open Lean Meta Elab Tactic Command
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive Tamalean.Core.Refutation.Leaf

variable {Sig : GProtocolSignature}

/-! ## The leaves of a plan, as data -/

meta unsafe def evalLeavesImpl (e : Expr) :
    MetaM (Except String (List (List ConstraintD × LeafHint × Search.SearchCloser))) := do
  evalExpr (Except String (List (List ConstraintD × LeafHint × Search.SearchCloser)))
    (← mkAppM ``Except #[mkConst ``String, ← mkAppM ``List #[← mkAppM ``Prod
      #[← mkAppM ``List #[mkConst ``ConstraintD], ← mkAppM ``Prod #[mkConst ``LeafHint,
        mkConst ``Search.SearchCloser]]]]) e

/-- Evaluate `Search.leafPlanLeaves …` with the engine's compiled code. -/
@[implemented_by evalLeavesImpl]
meta def evalLeaves (_e : Expr) :
    MetaM (Except String (List (List ConstraintD × LeafHint × Search.SearchCloser))) :=
  return .error "not evaluated"

/-! ## Proving the leaves -/

/-- `Leaf.closeRealized` with `grind` under the smaller limits of
`tamalean.test.grindLeaves.small`, with the lemma sets `extra` of the registry's theory. -/
meta def closeSmall (g : MVarId) (extra : Array String := #[]) : TacticM (Except MessageData String) := do
  let s ← saveState
  let params ← (#["tamalean_leaf"] ++ extra).mapM fun a =>
    `(Lean.Parser.Tactic.grindParam| $(mkIdent (Name.mkSimple a)):ident)
  for (name, tac) in [("omega", ← `(tactic| omega)),
      ("grind", ← `(tactic| grind -abstractProof (splits := 2) (ematch := 2) (gen := 4)
        (instances := 200) only [$params,*]))] do
    let ok ← tryCatchRuntimeEx
      (do setGoals [g]; evalTactic tac; pure (← getGoals).isEmpty) (fun _ => pure false)
    if ok then return .ok name
    s.restore
  return .error "not closed"

/-- What happened to one leaf: its index, whether the oracle sends it to Lean's context, the
closer that judged it closed, and whether the leaf tactics close it. -/
structure LeafOutcome where
  idx : Nat
  lean : Bool
  closer : Search.SearchCloser
  closed : Bool

/-- What happened to the leaves of one lemma. -/
structure Result where
  outcomes : Array LeafOutcome := #[]
  axioms : Array Name := #[]

/-- The leaves of `thm` (over every trace when `overEveryTrace`), each proved as the theorem
`<namespace>.<thm>.leaf_<k>` by the leaf tactics, on the goal of `thm`'s statement. -/
meta def runLemma (thm : Name) (overEveryTrace : Bool) (out : IO.Ref Result) : TacticM Unit := do
  if overEveryTrace then enterSeedOverEveryTrace else enterSeed "certify"
  if (← getGoals).isEmpty then
    out.set {}
    return
  seedWithClause none
  let g ← getMainGoal
  let timing := tamalean.test.grindLeaves.timing.get (← getOptions)
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let R? ← if overEveryTrace then pure none else pure (some (← recoverNonRedundantHyp).1)
    -- as `certify` runs the search: with the registry's graph sources where it has them
    let graph? ← graphSources? "#grind_leaves" registry R?
    let noCriteria ← mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some registry]
    -- and with the flag of the registry's theory (`withTheoryLeaves`)
    let D ← withTheoryLeaves registry (← criteriaData (R?.getD noCriteria))
    let D ← match graph? with
      | some G => pure (← withGraphData sig registry D none G).1
      | none => pure D
    let fuel := tamalean.test.grindLeaves.fuel.get (← getOptions)
    let data ← match ← evalLeaves
        (← mkAppM ``Search.leafPlanLeaves #[registry, D, mkNatLit fuel, ctx]) with
      | .ok d => pure d
      | .error e => throwError "#grind_leaves: {thm}: {e}"
    -- each leaf, a theorem of its own
    let base := (← getCurrNamespace) ++ Name.mkSimple (thm.componentsRev.headD .anonymous).toString
    let cache ← Leaf.Cache.new
    let saved ← getGoals
    let mut res : Result := {}
    let mut axioms : Std.HashSet Name := {}
    for (leaf, hint, closer) in data, k in [0:data.length] do
      let lit ← ctxLiteral "#grind_leaves" sig registry leaf
      let stmt ← withLocalDeclD `dt (← inferType dt) fun dt' => do
        withLocalDeclD `htr (← mkAppM `Tamalean.Core.GRuleRegistry.DetailedTraces #[registry, dt'])
          fun htr => do
        withLocalDeclD `hfu (← mkAppM `Tamalean.Core.GDetailedTrace.FreshUnique #[dt'])
          fun hfu => do
          let body ← mkArrow
            (← mkAppM `Tamalean.Core.Refutation.Checker.CtxRealized #[registry, dt', lit])
            (mkConst ``False)
          match R? with
          | none => mkForallFVars #[dt', htr, hfu] body
          | some R =>
            withLocalDeclD `hnonredundant
                (← mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R, dt']) fun hn =>
              mkForallFVars #[dt', htr, hfu, hn] body
      if stmt.hasFVar || stmt.hasExprMVar then
        throwError "#grind_leaves: {thm}: the statement of leaf {k} is not closed"
      let m ← mkFreshExprMVarAt {} {} stmt .syntheticOpaque
      let (_, lg) ← m.mvarId!.introNP (if R?.isSome then 4 else 3)
      let t₀ ← IO.monoNanosNow
      let group := closer == .groupConflict
      let realized ← withTheReader Core.Context
        (fun c => { c with maxRecDepth := Leaf.leafRecDepth }) (realizeLeaf cache lg)
      let realized ← if group then withGroupFacts cache lg realized else pure realized
      let t₁ ← IO.monoNanosNow
      let h₀ ← IO.getNumHeartbeats
      let outcome ← withTheReader Core.Context
          (fun c => { c with maxRecDepth := Leaf.leafRecDepth }) do
        if tamalean.test.grindLeaves.small.get (← getOptions) then
          closeSmall realized (← closerAttrs cache group)
        else closeRealized realized (← closerAttrs cache group)
      let hb := (← IO.getNumHeartbeats) - h₀
      let t₂ ← IO.monoNanosNow
      let lean := hint == .lean
      let .ok by_ := outcome | do
        res := { res with
          outcomes := res.outcomes.push { idx := k, lean, closer, closed := false } }
        if timing then
          logInfo m!"LEAF {thm} {k} size={leaf.length} prelude={(t₁ - t₀) / 1000}us \
            closer=failed {(t₂ - t₁) / 1000}us heartbeats={hb / 1000}"
        continue
      let value ← instantiateMVars m
      let name := base ++ Name.mkSimple s!"leaf_{k}"
      let decl := Declaration.thmDecl { name, levelParams := [], type := stmt, value }
      let t₃ ← IO.monoNanosNow
      withOptions (fun o => Elab.async.set o false) <| addDecl decl
      let t₄ ← IO.monoNanosNow
      for a in ← collectAxioms name do axioms := axioms.insert a
      res := { res with outcomes := res.outcomes.push { idx := k, lean, closer, closed := true } }
      if timing then
        logInfo m!"LEAF {thm} {k} size={leaf.length} prelude={(t₁ - t₀) / 1000}us \
          closer={by_} {(t₂ - t₁) / 1000}us heartbeats={hb / 1000} \
          kernel={(t₄ - t₃) / 1000}us"
    setGoals saved
    let allowed := [``propext, ``Classical.choice, ``Quot.sound]
    for a in axioms do
      unless allowed.contains a do
        throwError "#grind_leaves: {thm}: a leaf's proof depends on the axiom {a}"
    out.set { res with axioms := (allowed.filter axioms.contains).toArray }

/-- A leaf the oracle sends to Lean's context that the tactics do not close, and that `certify`
falls back to its reflected closer for: the test that judged it closed is one
(`Search.LeafPlanData.fallbacks`). -/
meta def LeafOutcome.fallsBack (o : LeafOutcome) : Bool :=
  o.lean && !o.closed && o.closer.named?.isSome

/-- One lemma's line of the log: how many leaves, how many the oracle sends to Lean's context and
whether the tactics close them (a leaf they do not close is named, with the closer that judged it
closed, and `NOT CLOSED`, or among those `by the fallback` when that closer is a reflected one),
and the leaves it sends to a reflected closer, each with that closer (and `closed` when the
tactics close it all the same). -/
meta def Result.render (id : Name) (r : Result) : String :=
  let n := r.outcomes.size
  let lean := r.outcomes.filter (·.lean)
  let open_ := lean.filter (!·.closed)
  let failed := open_.filter (!·.fallsBack) |>.toList.map fun o =>
    s!"{o.idx} ({o.closer.name}) NOT CLOSED"
  let fallback := open_.filter (·.fallsBack) |>.toList.map fun o =>
    s!"{o.idx} ({o.closer.name})"
  let refl := r.outcomes.filter (!·.lean) |>.toList.map fun o =>
    s!"{o.idx} ({o.closer.name}{if o.closed then ", closed" else ""})"
  if lean.size == n && open_.isEmpty then
    s!"{id}: {Search.plural n "leaf" "leaves"}, {if n == 1 then "" else "all "}in Lean's context \
      and closed"
  else
    let leanPart := if open_.isEmpty then s!"{lean.size} in Lean's context, all closed"
      else s!"{lean.size} in Lean's context, {lean.size - open_.size} closed\
        {if failed.isEmpty then "" else ": " ++ ", ".intercalate failed}"
    let fallbackPart := if fallback.isEmpty then ""
      else s!"; {fallback.length} by the fallback to its reflected closer: \
        {", ".intercalate fallback}"
    let reflPart := if refl.isEmpty then ""
      else s!"; {refl.length} by a reflected closer: {", ".intercalate refl}"
    s!"{id}: {Search.plural n "leaf" "leaves"}; {leanPart}{fallbackPart}{reflPart}"

/-- `#grind_leaves certify [thm₁, …] certify_all_traces [thm₁', …]`: prove every leaf of the plans
`certify` (and `certify_all_traces`) find for these lemmas with the leaf tactics, and log what
the oracle sends where and what the tactics close. -/
syntax (name := grindLeavesCmd) "#grind_leaves" (" certify " "[" ident,* "]")?
  (" certify_all_traces " "[" ident,* "]")? : command

@[command_elab grindLeavesCmd]
meta def elabGrindLeaves : CommandElab := fun stx => do
  let (cs, as) ← match stx with
    | `(#grind_leaves $[certify [$cs,*]]? $[certify_all_traces [$as,*]]?) =>
        pure ((cs.map (·.getElems)).getD #[], (as.map (·.getElems)).getD #[])
    | _ => throwUnsupportedSyntax
  let mut lines : Array String := #[]
  let mut all : Array LeafOutcome := #[]
  let mut axioms : Std.HashSet Name := {}
  for (id, overEveryTrace) in cs.map (·, false) ++ as.map (·, true) do
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let out ← IO.mkRef ({} : Result)
    liftTermElabM do
      let ty ← exposeStatement (← getConstInfo thm).type
      let goal ← mkFreshExprSyntheticOpaqueMVar ty
      discard <| Tactic.run goal.mvarId! (runLemma thm overEveryTrace out)
    let r ← out.get
    all := all ++ r.outcomes
    for a in r.axioms do axioms := axioms.insert a
    lines := lines.push (r.render id.getId)
  let axs := ", ".intercalate
    ([``propext, ``Classical.choice, ``Quot.sound].filter axioms.contains |>.map toString)
  let lean := all.filter (·.lean)
  let refl := all.filter (!·.lean)
  let leanClosed := (lean.filter (·.closed)).size
  let fallback := (all.filter (·.fallsBack)).size
  let leanPart := if leanClosed == lean.size then s!"{lean.size} in Lean's context, all closed"
    else s!"{lean.size} in Lean's context, {leanClosed} closed"
  let fallbackPart := if fallback == 0 then "" else s!", {fallback} by the fallback"
  logInfo m!"{"\n".intercalate lines.toList}\n\
    total: {all.size} leaves; {leanPart}{fallbackPart}; {refl.size} by a reflected closer, of \
    which the leaf tactics close {(refl.filter (·.closed)).size}; axioms: {axs}"

end Tamalean.Test.Tactics.GrindLeaves
