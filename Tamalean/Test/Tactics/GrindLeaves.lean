import Tamalean.Core
import Batteries.Tactic.OpenPrivate

/-!
# Every leaf of `certify`'s plans, closed in Lean's context: the harness

`#grind_leaves certify [thm₁, …] certify_all_traces [thm₁', …]` takes lemmas a file proves by
`certify` (and by `certify_all_traces`), and for each of them:

* enters its statement as `certify` does (`refute_enter`, or the entry over every trace) and seeds
  the registry's default lemmas;
* runs `certify`'s search, compiled (`Search.synthPlanE`), and walks the plan it finds as the
  checker does (`checkReductionR`), collecting **every leaf**: the explicit `.close` leaves, which
  the reflected closer closes in `certify`, and every branch a reduction prunes, which the
  syntactic closer closes there;
* states each leaf as a theorem of its own, `∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
  [R.NonRedundant dt →] CtxRealized registry dt leaf → False`, and proves it with the leaf
  tactics alone (`Leaf.realizeLeaf`, then `Leaf.closeRealized`: `omega`, then `grind` with the
  translation lemmas): no reflected closer is involved.  The kernel checks each theorem when it is
  added, and the harness checks that it depends on no axiom but `propext`, `Classical.choice` and
  `Quot.sound`.

It logs, per lemma, how many leaves there are and how many the tactics close, and the total; a
leaf they do not close is named with the disjunct of the reflected closer that closes it in
`certify` (`closedBy`).  The files that use it pin that log.  The lemmas themselves are not
proved again: their files prove them by `certify`.  The leaves come out of the search as data
(`ConD`) and are rebuilt as literal terms here, as `certify` rebuilds its plans.

Three options are for measurements: `tamalean.test.grindLeaves.timing` logs, for each leaf, its
size and what its realization, its closer (with the heartbeats it spent) and the kernel's check
of its theorem took; `tamalean.test.grindLeaves.small` runs `grind` under smaller limits than the
leaf tactics pin; `tamalean.test.grindLeaves.fuel` sets the search's fuel, for a lemma
`certify n` proves.
-/

/-- Log, for every leaf `#grind_leaves` proves, what its realization, its closer and the kernel's
check took. -/
register_option tamalean.test.grindLeaves.timing : Bool := {
  defValue := false
  descr := "`#grind_leaves` logs the time of every leaf's realization, closer and kernel check"
}

/-- Close the leaves with `grind` under smaller limits than the leaf tactics pin (`splits` 2,
`ematch` 2, `gen` 4, `instances` 200), after `omega`: how much the pinned limits matter. -/
register_option tamalean.test.grindLeaves.small : Bool := {
  defValue := false
  descr := "`#grind_leaves` closes the leaves with `grind` under smaller limits (measurements)"
}

/-- The fuel of the search `#grind_leaves` runs (`certify`'s default, 26, unless set): a lemma
that `certify n` proves needs `n`. -/
register_option tamalean.test.grindLeaves.fuel : Nat := {
  defValue := 26
  descr := "the fuel of the search `#grind_leaves` runs"
}

/-- Log the realized goal of every leaf the tactics do not close (experiment). -/
register_option tamalean.test.grindLeaves.show : Bool := {
  defValue := false
  descr := "`#grind_leaves` logs the realized goal of every leaf it does not close"
}

/-- Only the leaves with these indices (comma-separated; empty: all), for experiments. -/
register_option tamalean.test.grindLeaves.select : String := {
  defValue := ""
  descr := "`#grind_leaves` proves only the leaves with these indices (comma-separated)"
}

/-- More `grind` attributes for the closer (comma-separated), for experiments. -/
register_option tamalean.test.grindLeaves.attrs : String := {
  defValue := ""
  descr := "`#grind_leaves` adds these `grind` attributes to the closer (comma-separated)"
}

namespace Tamalean.Test.Tactics.GrindLeaves

open Lean Meta Elab Tactic Command
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive Tamalean.Core.Refutation.Leaf

open private mkSymCtx fmlE factE patE from Tamalean.Engine.Tactics.RefutationInteractive

variable {Sig : GProtocolSignature}

/-! ## The leaves of a plan, as data -/

/-- A constraint with every signature-specific part replaced by an index, as `PlanD` has them; a
rule is its index in the registry's rules. -/
inductive ConD where
  | formula (f : FmlD)
  | frPremise (n : PatD) (slot : Nat)
  | factInState (F : FactD) (slot : Nat)
  | premiseAt (F : FactD) (slot : Nat)
  | isFresh (p : PatD)
  | isConst (p : PatD)
  | ruleAt (rule : Nat) (slot : Nat)
  | conclusionAt (F : FactD) (slot : Nat)
  deriving Inhabited

/-- A constraint, encoded. -/
def encCon (registry : GRuleRegistry Sig) : Constraint Sig → Option ConD
  | .formula φ => (encFml registry φ).map .formula
  | .frPremise n s => (encPat Sig n).map (.frPremise · s.val)
  | .factInState F s => (encFact registry F).map (.factInState · s.val)
  | .premiseAt F s => (encFact registry F).map (.premiseAt · s.val)
  | .termCondition (.isFresh p) => (encPat Sig p).map .isFresh
  | .termCondition (.isConst p) => (encPat Sig p).map .isConst
  | .ruleAt rule s => (registry.rules.findIdx? (decide <| · = rule)).map (.ruleAt · s.val)
  | .conclusionAt F s => (encFact registry F).map (.conclusionAt · s.val)

/-- The checker prunes the branch inside its reduction: the syntactic closer closes it
(`checkReductionPrunedR`, `checkReductionPruned`). -/
def pruned (registry : GRuleRegistry Sig) (br : Ctx Sig) : Bool :=
  checkCloserF registry.theory.freshSafe br .contra registry.theory.constructorStructural

mutual
/-- Every leaf of `plan` from `ctx`, in the checker's order: an explicit leaf, and every branch a
reduction prunes. -/
partial def leaves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Plan Sig → List (Ctx Sig)
  | .close _ => [ctx]
  | .reduce r cases =>
      match checkReductionR registry refs D ctx r with
      | none => []
      | some ctxs =>
          ctxs.filter (pruned registry) ++
            leavesList registry refs D (ctxs.filter (!pruned registry ·)) cases
/-- `leaves` of each sub-plan, from its branch. -/
partial def leavesList (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) : List (Ctx Sig) → List (Plan Sig) → List (Ctx Sig)
  | c :: cs, p :: ps => leaves registry refs D c p ++ leavesList registry refs D cs ps
  | _, _ => []
end

/-- The first of the reflected closer's disjuncts that closes `ctx`, in its order (`checkCloserT`,
then the criteria's forbidden patterns): what closes the leaf in `certify`. -/
def closedBy (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) : String :=
  let named : List (String × (Unit → Bool)) := [
    ("syntactic", fun _ => pruned registry ctx),
    ("clashEquation", fun _ => clashEquation registry ctx),
    ("openContra", fun _ => openContra registry ctx),
    ("sortedClash", fun _ => sortedClash registry ctx),
    ("atomDistinctClash", fun _ => atomDistinctClash registry ctx),
    ("timeGuardClash", fun _ => timeGuardClash registry ctx),
    ("orderClash", fun _ => orderClash ctx),
    ("cyclicOrder", fun _ => cyclicOrder ctx),
    ("slotEqClash", fun _ => slotEqClash ctx),
    ("adjacentClash", fun _ => adjacentClash ctx),
    ("occursClash", fun _ => occursClash registry ctx),
    ("a forbidden pattern", fun _ => D.patterns.any fun p => p ctx)]
  ((named.find? fun (_, f) => f ()).map (·.1)).getD "nothing"

/-- The leaves of the plan `certify`'s search finds, encoded, with the reflected closer's
disjunct that closes each (`closedBy`), or why there are none. -/
structure LeavesD where
  ctxs : List (List ConD)
  closers : List String := []
  report : String := ""
  deriving Inhabited

/-- Run `certify`'s search from `ctx` and collect the leaves of its plan. -/
def leavesData (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : LeavesD :=
  match Search.synthPlanE registry refs D fuel ctx with
  | .error _ => { ctxs := [], report := "the search fails" }
  | .ok plan =>
      let ls := leaves registry refs D ctx plan
      match ls.mapM (·.mapM (encCon registry)) with
      | some ctxs => { ctxs, closers := ls.map (closedBy registry D) }
      | none => { ctxs := [], report := "a leaf cannot be encoded" }

private unsafe def evalLeavesImpl (e : Expr) : MetaM LeavesD :=
  evalExpr LeavesD (mkConst ``LeavesD) e

/-- Evaluate `leavesData …` with the engine's compiled code. -/
@[implemented_by evalLeavesImpl]
def evalLeaves (_e : Expr) : MetaM LeavesD := return default

/-! ## Proving the leaves -/

/-- `Leaf.closeRealized` with `grind` under the smaller limits of
`tamalean.test.grindLeaves.small`. -/
def closeSmall (g : MVarId) (extra : Array String := #[]) : TacticM (Except MessageData String) := do
  let s ← saveState
  let names := ", ".intercalate (#["tamalean_leaf"] ++ extra).toList
  let src := s!"grind -abstractProof (splits := 2) (ematch := 2) (gen := 4) (instances := 200) \
    only [{names}]"
  let grindStx ← match Parser.runParserCategory (← getEnv) `tactic src with
    | .ok stx => pure (⟨stx⟩ : TSyntax `tactic)
    | .error e => throwError "closeSmall: {e}"
  for (name, tac) in [("omega", ← `(tactic| omega)), ("grind", grindStx)] do
    let ok ← tryCatchRuntimeEx
      (do setGoals [g]; evalTactic tac; pure (← getGoals).isEmpty) (fun _ => pure false)
    if ok then return .ok name
    s.restore
  return .error "not closed"

/-- What happened to the leaves of one lemma. -/
structure Result where
  leaves : Nat
  closed : Nat
  /-- The leaves the tactics do not close, by index, with the reflected closer's disjunct that
  closes them. -/
  failed : Array (Nat × String) := #[]
  axioms : Array Name := #[]

/-- The leaves of `thm` (over every trace when `overEveryTrace`), each proved as the theorem
`<namespace>.<thm>.leaf_<k>` by the leaf tactics, on the goal of `thm`'s statement. -/
def runLemma (thm : Name) (overEveryTrace : Bool) (out : IO.Ref Result) : TacticM Unit := do
  if overEveryTrace then enterSeedOverEveryTrace else refuteEnterCore none "certify"
  if (← getGoals).isEmpty then
    out.set { leaves := 0, closed := 0 }
    return
  seedWithClause none
  let g ← getMainGoal
  let timing := tamalean.test.grindLeaves.timing.get (← getOptions)
  g.withContext do
    let (sig, registry, dt, ctx) ← parseInteractiveGoal g
    let refs ← elabRefs registry none overEveryTrace
    let R? ← if overEveryTrace then pure none else pure (some (← recoverNonRedundantHyp).1)
    let noCriteria ← mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some registry]
    let D ← criteriaData (R?.getD noCriteria)
    let fuel := tamalean.test.grindLeaves.fuel.get (← getOptions)
    let data ← evalLeaves (← mkAppM ``leavesData #[registry, refs, D, mkNatLit fuel, ctx])
    unless data.report.isEmpty do throwError "#grind_leaves: {thm}: {data.report}"
    -- the leaves, rebuilt
    let sc ← mkSymCtx "#grind_leaves" sig registry
    let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
      (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
    let rules := mkApp2 (mkConst ``GRuleRegistry.rules) sig registry
    let ruleE (i : Nat) : MetaM Expr := do
      let v ← kernelWhnf (← mkAppM ``List.head? #[← mkAppM ``List.drop #[mkNatLit i, rules]])
      match_expr v with
      | Option.some _ x => return x
      | _ => throwError "#grind_leaves: rule {i} is not in the registry"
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
      | .ruleAt i s => return mkApp3 (mkConst ``Constraint.ruleAt) sig (← ruleE i) (timeE s)
      | .conclusionAt F s =>
          return mkApp3 (mkConst ``Constraint.conclusionAt) sig (← factE sc F) (timeE s)
    let cTy ← mkAppM ``Constraint #[sig]
    -- each leaf, a theorem of its own
    let base := (← getCurrNamespace) ++ Name.mkSimple (thm.componentsRev.headD .anonymous).toString
    let cache ← Leaf.Cache.new
    let saved ← getGoals
    let mut res : Result := { leaves := data.ctxs.length, closed := 0 }
    let mut axioms : Std.HashSet Name := {}
    let select := ((tamalean.test.grindLeaves.select.get (← getOptions)).splitOn ",").filterMap
      (·.trimAscii.toString.toNat?)
    let showFailed := tamalean.test.grindLeaves.show.get (← getOptions)
    for leaf in data.ctxs, k in [0:data.ctxs.length] do
      unless select.isEmpty || select.contains k do continue
      let lit ← mkListLit cTy (← (leaf.mapM conE : MetaM (List Expr)))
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
      let realized ← realizeLeaf cache lg
      let t₁ ← IO.monoNanosNow
      let h₀ ← IO.getNumHeartbeats
      let extra := ((tamalean.test.grindLeaves.attrs.get (← getOptions)).splitOn ",").filterMap
        fun a => if a.trimAscii.isEmpty then none else some a.trimAscii.toString
      let outcome ← if tamalean.test.grindLeaves.small.get (← getOptions) then
          closeSmall realized ((← cache.attrs.get) ++ extra.toArray)
        else closeRealized realized ((← cache.attrs.get) ++ extra.toArray)
      let hb := (← IO.getNumHeartbeats) - h₀
      let t₂ ← IO.monoNanosNow
      let .ok by_ := outcome | do
        res := { res with failed := res.failed.push (k, data.closers.getD k "?") }
        if showFailed then
          logInfo m!"FAILED {thm} {k} ({data.closers.getD k "?"}):\n{MessageData.ofGoal realized}"
          if let .error failure := outcome then
            logInfo m!"FAILURE {thm} {k}:\n{failure}"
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
      res := { res with closed := res.closed + 1 }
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

/-- `#grind_leaves certify [thm₁, …] certify_all_traces [thm₁', …]`: prove every leaf of the plans
`certify` (and `certify_all_traces`) find for these lemmas with the leaf tactics, and log the
counts. -/
syntax (name := grindLeavesCmd) "#grind_leaves" (" certify " "[" ident,* "]")?
  (" certify_all_traces " "[" ident,* "]")? : command

@[command_elab grindLeavesCmd]
def elabGrindLeaves : CommandElab := fun stx => do
  let (cs, as) ← match stx with
    | `(#grind_leaves $[certify [$cs,*]]? $[certify_all_traces [$as,*]]?) =>
        pure ((cs.map (·.getElems)).getD #[], (as.map (·.getElems)).getD #[])
    | _ => throwUnsupportedSyntax
  let mut lines : Array String := #[]
  let mut total : Nat := 0
  let mut closed : Nat := 0
  let mut axioms : Std.HashSet Name := {}
  for (id, overEveryTrace) in cs.map (·, false) ++ as.map (·, true) do
    let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let out ← IO.mkRef ({ leaves := 0, closed := 0 } : Result)
    liftTermElabM do
      let ty ← exposeStatement (← getConstInfo thm).type
      let goal ← mkFreshExprSyntheticOpaqueMVar ty
      discard <| Tactic.run goal.mvarId! (runLemma thm overEveryTrace out)
    let r ← out.get
    total := total + r.leaves
    closed := closed + r.closed
    for a in r.axioms do axioms := axioms.insert a
    let left := if r.failed.isEmpty then ""
      else s!"; left: {", ".intercalate (r.failed.toList.map fun (k, c) => s!"{k} ({c})")}"
    lines := lines.push s!"{id.getId}: {r.closed} of {r.leaves} leaves closed{left}"
  let axs := ", ".intercalate
    ([``propext, ``Classical.choice, ``Quot.sound].filter axioms.contains |>.map toString)
  logInfo m!"{"\n".intercalate lines.toList}\n\
    total: {total} leaves, {closed} closed by the leaf tactics; axioms: {axs}"

end Tamalean.Test.Tactics.GrindLeaves
