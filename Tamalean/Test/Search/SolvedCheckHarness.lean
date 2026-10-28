import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Core.Normalized.Providers
import Tamalean.Core.Normalized.WitnessSound

/-!
# The solved check against the trace builder: the harness

The solved check (`SolvedForm.firstFailure`, `Tamalean/Engine/Search/SolvedCheck.lean`) says
when an open leaf of a failed search is solved.  The theorem planned on it says that a solved
leaf has a valid non-redundant trace that realizes it, the one the construction builds
(`SolvedForm.build`).  What is proved of that is its last step
(`Builtin.realized_of_realizesB`): a trace that passes the checks below realizes its leaf; and
that the construction's trace replays, generates each fresh name once and is non-redundant, from
every leaf (`SolvedForm.sound_of_buildRealized`).  That it passes the other checks on every solved
leaf is not proved.  This module confronts
the two on a leaf: `solved_table` runs the search of `certify` on a lemma and prints, for every
leaf it leaves open,

* **solved**: whether the check accepts the leaf, and the first condition it fails if not;
* **builds**: whether the construction builds a trace from it;
* **checks**: whether the kernel accepts the witness check of that trace against the lemma's
  negation (`Witness.check`, evaluated by the kernel's reducer on the trace as a literal term,
  as `certify` has it evaluated before it reports an attack);
* **non-redundant**: whether the built-in redundancy criteria keep the trace
  (`Witness.nonRedundantB`, with the data of the model's criteria, by the kernel too);
* **realizes**: whether the trace realizes the leaf: the valuations the construction recorded
  (`Witness.Realization`: the values of the leaf's metavariables, and the time points of its
  slots) satisfy every constraint of its context (`Witness.realizesB`, by the kernel, on the
  trace, the realization and the context as literal terms).

A leaf the check accepts must have all four: the table's last line says whether that holds, and
a pinned table fails when it does not.  The converse does not hold, and the table marks the
leaves that give a trace although the check rejects them.

The three verdicts on a trace are the hypotheses of `Builtin.realized_of_realizesB`, for a
model whose criteria are the built-in ones (the witness check gives that the trace replays and
generates each fresh name once), so a leaf with all three has a valid trace that the criteria
keep and that realizes its context, by that theorem.  Nothing is searched for: the time points
are the construction's, and a leaf whose trace does not realize it under them is reported with
the first constraint that fails, and the time points of its slots.  The compiled evaluators run
first, and the kernel must agree with them.
-/

namespace Tamalean.Test.Search.SolvedCheck

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature}

/-! ## Whether a trace realizes its leaf -/

/-- **Whether a witness realizes a leaf**, in a word: `yes` when every constraint of the context
holds on it under the realization the construction recorded (`Witness.realizesB`); else `no`,
with the first constraint that does not, and the time points of its slots. -/
def realizes (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (w : List (StepD Sig))
    (r : Realization Sig) : String :=
  if !providersB (traceOfD registry w) r.π then
    "no (the providers the construction recorded are no provider assignment of the trace)" else
  match ctx.find? fun c => !c.holdsB registry w r.tv r.iv r.π with
  | none => "yes"
  | some c =>
      let pr := leafPrinter registry ctx
      let what := match c with
        | .formula φ => pr.formula φ
        | .factInState F s => s!"{pr.fact F} in the state at #{s.val}"
        | .premiseAt F s => s!"the premise {pr.fact F} at #{s.val}"
        | .frPremise n s => s!"the premise Fr({pr.pat n}) at #{s.val}"
        | .conclusionAt F s => s!"the conclusion {pr.fact F} at #{s.val}"
        | .ruleAt R s => s!"{R.name} at #{s.val}"
        | .termCondition c => toString c
        | .node s n =>
            s!"the step {n.rule.name}({pr.pats (n.rule.rule.params.map n.σ)}) at #{s.val}"
        | .edge s k t l => s!"the edge from conclusion {k} at #{s.val} to premise {l} at #{t.val}"
        | .chain s k t l =>
            s!"the chain from conclusion {k} at #{s.val} to premise {l} at #{t.val}"
        | .irreducible p => s!"{pr.pat p} is irreducible"
        | .irreducibleAC p => s!"{pr.pat p} is irreducible modulo AC"
      let slots := match c with
        | .formula φ => φ.freeTimeMetas
        | c => c.timeMetas
      let at_ := slots.eraseDups.map fun s => match r.times.find? (·.1 == s) with
        | some p => s!"#{s.val} at {p.2}"
        | none => s!"#{s.val} without a time point"
      s!"no ({what} does not hold: {", ".intercalate at_})"

/-! ## The table -/

/-- A leaf, confronted: whether its path ran out of fuel, the first condition of the solved
check it fails (none: it is solved), why the construction builds no trace from it (none: it
builds one), and for the trace the compiled verdicts of the witness check and of the criteria,
whether it realizes the leaf, and, encoded for the kernel, the trace, its realization and the
leaf's context. -/
structure Row where
  fuelOut : Bool
  failure : Option String
  unbuilt : Option String
  checks : Bool := false
  nonRedundant : Bool := false
  realizes : String := ""
  witness : Option WitnessD := none
  realization : Option RealizationD := none
  ctx : Option (List ConstraintD) := none
  deriving Inhabited

/-- **The rows of a search**: the search of `certify` from `ctx` with `fuel`, and each of its
open leaves confronted; `none` when the search finds a plan.  `lemmas` are the lemmas seeded
into `ctx`, and `ψ` the formula a trace must satisfy: the lemma's negation. -/
def leafRows (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (ψ : TraceFormula Sig) : Option (List Row) :=
  match synthPlanE registry refs D fuel ctx with
  | .ok _ => none
  | .error leaves =>
      let seeded := ReusableLemma.seededFormulas lemmas ctx
      some <| leaves.map fun l =>
        let (pr, raw) := leafPrinters registry l.ctx
        let failure := match SolvedForm.leafFailure registry refs D seeded l with
          | .ok f => f.map (failureText pr raw l.ctx)
          | .error why => some s!"the leaf's path does not replay: {why}"
        match SolvedForm.buildRealized registry refs D l with
        | .error e => { fuelOut := l.fuelOut, failure, unbuilt := some e }
        | .ok (w, r) =>
            { fuelOut := l.fuelOut, failure, unbuilt := none
              checks := Witness.check registry ψ w
              nonRedundant := nonRedundantB registry D w
              realizes := realizes registry l.ctx w r
              witness := encodeWitness w
              realization := encodeRealization r
              ctx := encodeCtx registry l.ctx }

/-- **The seed with one free name renamed**: its free slot `#a` renamed `#b` (`slot`), or its
free metavariable `?a` renamed `?b`.  Where `#a` (`?a`) is free only, the seed means what the
seed of the lemma means, with a free name numbered like a binder of its formulas. -/
def renameSeed (slot : Bool) (a b : Nat) (ctx : Ctx Sig) : Ctx Sig :=
  ctx.map (Constraint.rename (fun m => if !slot && m.val == a then .metaVar ⟨b⟩ else .metaVar m)
    (fun s => if slot && s.val == a then ⟨b⟩ else s))

/-- Whether the search of `certify` from `ctx` with `fuel` finds a plan that the checker accepts
(`checkPlanR`). -/
def planChecks (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (fuel : Nat)
    (ctx : Ctx Sig) : Bool :=
  match synthPlanE registry refs D fuel ctx with
  | .ok plan => checkPlanR registry refs D ctx plan
  | .error _ => false

open Lean Meta Elab Tactic Tamalean.Core.Refutation.Interactive

private unsafe def evalRowsImpl (e : Expr) : MetaM (Option (List Row)) := do
  evalExpr (Option (List Row)) (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``Row]]) e

@[implemented_by evalRowsImpl]
private def evalRows (_e : Expr) : MetaM (Option (List Row)) := return none

private def yn (b : Bool) : String := if b then "yes" else "no"

private unsafe def evalBoolImpl (e : Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolImpl]
private def evalBool (_e : Expr) : MetaM Bool := return false

/-- **The kernel's verdict on the realization of a row**: whether the kernel evaluates
`Witness.realizesB` to `true` on the row's trace, realization and context, each rebuilt as a
literal term, with the time it takes, in milliseconds.  It must agree with the compiled verdict
of the row. -/
private def kernelRealizes (tacticName : String) (i : Nat) (sig registry : Expr) (row : Row) :
    MetaM (Bool × Nat) := do
  let (some w, some r, some ctx) := (row.witness, row.realization, row.ctx)
    | throwError "{tacticName}: {i}: the trace, its realization or the leaf's context could not \
        be encoded"
  let wE ← witnessLiteral tacticName sig registry w
  let rE ← realizationLiteral tacticName sig registry r
  let ctxE ← ctxLiteral tacticName sig registry ctx
  let π := mkApp2 (mkConst ``Witness.Realization.π) sig rE
  let dt := mkAppN (mkConst ``Witness.traceOfD) #[sig, registry, wE]
  let (ok, ms) ← kernelAccepts <| mkApp2 (mkConst ``and)
    (mkAppN (mkConst ``providersB) #[sig, dt, π])
    (mkAppN (mkConst ``Witness.realizesB)
      #[sig, registry, wE, mkApp2 (mkConst ``Witness.Realization.tv) sig rE,
        mkApp2 (mkConst ``Witness.Realization.iv) sig rE, π, ctxE])
  unless ok == (row.realizes == "yes") do
    throwError "{tacticName}: {i}: the kernel and the compiled evaluator disagree on whether \
      the trace realizes the leaf"
  return (ok, ms)

/-- **The kernel's verdict on the criteria**: whether the kernel evaluates
`Witness.nonRedundantB` to `true` on the row's trace, with the criteria's data `D`.  It must
agree with the compiled verdict of the row. -/
private def kernelNonRedundant (tacticName : String) (i : Nat) (sig registry D wE : Expr)
    (row : Row) : MetaM Bool := do
  let (ok, _) ← kernelAccepts (mkAppN (mkConst ``Witness.nonRedundantB) #[sig, registry, D, wE])
  unless ok == row.nonRedundant do
    throwError "{tacticName}: {i}: the kernel and the compiled check of the criteria disagree"
  return ok

/-- The goal's seed `ctx₀`, renamed as a `renaming` clause asks (`renameSeed`). -/
private def renamedSeed (tacticName : String) (what? : Option Ident)
    (a? b? : Option (TSyntax `num)) (ctx₀ : Expr) : MetaM Expr := do
  match what?, a?, b? with
  | some what, some a, some b =>
      unless what.getId == `slot || what.getId == `var do
        throwError "{tacticName}: `renaming` takes `slot` or `var`"
      mkAppM ``renameSeed #[toExpr (what.getId == `slot), mkNatLit a.getNat, mkNatLit b.getNat,
        ctx₀]
  | _, _, _ => pure ctx₀

/-- `solved_table [fuel] [using S] [with lemmas]` runs the search of `certify` on the goal, an
all-traces lemma, and reports, as an error, a line for each open leaf: whether the solved check
accepts it, whether a trace is built from it, and whether the kernel accepts the witness check
of that trace against the lemma's negation, finds that the built-in criteria keep the trace, and
finds that the trace realizes the leaf under the realization the construction recorded.  The
last line says whether every solved leaf has all four.  With `tamalean.certifyStats`, the
kernel's times on each trace are logged.  With `renaming slot a b` (`renaming var a b`), the
search runs from the goal's seed with its free slot `#a` (metavariable `?a`) renamed `#b`
(`?b`, `renameSeed`), and a plan it finds is confronted with the checker. -/
syntax (name := solvedTableStx)
  "solved_table" (ppSpace num)? (" using " term)? (" with " term)?
    (" renaming " ident ppSpace num ppSpace num)? : tactic

elab_rules : tactic
  | `(tactic| solved_table $[$fuel?]? $[using $refs?]? $[with $lemmas?]?
      $[renaming $what? $a? $b?]?) => do
    let fuel := (fuel?.map (·.getNat)).getD 26
    let refsStx? := refs?.map (·.raw)
    let lemmasStx? := lemmas?.map (·.raw)
    let t ← (← getMainGoal).getType
    let (registry₀, φ) ← match ← readStatement t with
      | .holds (some registry) φ | .holdsNormalized registry φ
      | .holdsNonRedundant registry _ φ => pure (registry, φ)
      | _ => throwError "solved_table: the goal is no all-traces lemma"
    let sig₀ := (← whnfR (← inferType registry₀)).getAppArgs[0]!
    let ψ := mkApp2 (mkConst ``TraceFormula.neg) sig₀ (← instantiateMVars φ)
    refuteEnterCore refsStx? "solved_table"
    if (← getGoals).isEmpty then throwError "solved_table: the goal closes when it is entered"
    seedWithClause lemmasStx?
    let g ← getMainGoal
    g.withContext do
      let (sig, registry, _, ctx₀) ← parseInteractiveGoal g
      let refsExpr ← noRefs registry
      let lemmasExpr ← elabLemmas registry lemmasStx?
      let D := (← stepData "solved_table" sig registry
        (← elabUsing sig refsStx?)).D
      let ctx ← renamedSeed "solved_table" what? a? b? ctx₀
      let some rows ← evalRows (← mkAppM ``leafRows
          #[registry, refsExpr, D, lemmasExpr, mkNatLit fuel, ctx, ψ])
        | if what?.isSome then
            let ok ← evalBool (← mkAppM ``planChecks #[registry, refsExpr, D, mkNatLit fuel, ctx])
            throwError "solved_table: the search finds a plan, which the checker accepts: {yn ok}"
          else throwError "solved_table: the search finds a plan"
      let mut lines : Array String := #[]
      let mut sound := true
      let mut extra : Nat := 0
      let mut i : Nat := 0
      for row in rows do
        i := i + 1
        -- the kernel's verdicts on the witness check, the criteria and the realization
        let (kernel, nonRedundant, realized) ← match row.witness with
          | some w =>
              let wE ← witnessLiteral "solved_table" sig registry w
              let (ok, msCheck) ← kernelAccepts
                (mkAppN (mkConst ``Witness.check) #[sig, registry, ψ, wE])
              unless ok == row.checks do
                throwError "solved_table: leaf {i}: the kernel and the compiled witness check \
                  disagree"
              let nonRedundant ← kernelNonRedundant "solved_table" i sig registry D wE row
              let (realized, msRealizes) ← kernelRealizes "solved_table" i sig registry row
              if tamalean.certifyStats.get (← getOptions) then
                logInfo s!"solved_table: leaf {i}: a trace of {w.length} steps and a context of \
                  {(row.ctx.getD []).length} constraints; the kernel evaluates the witness check \
                  in {msCheck} ms and the realization in {msRealizes} ms"
              pure (ok, nonRedundant, realized)
          | none => pure (false, false, false)
        let solved := row.failure.isNone
        let good := row.unbuilt.isNone && kernel && nonRedundant && realized
        if solved && !good then sound := false
        if !solved && good then extra := extra + 1
        let cols := match row.unbuilt with
          | some e => s!"builds no ({e})"
          | none => s!"builds yes, checks {yn kernel}, non-redundant {yn nonRedundant}, \
              realizes {row.realizes}"
        let verdict := match row.failure with
          | none => "solved"
          | some f => s!"not solved ({f})"
        let mark := if solved && !good then "  ← NOT AS THE CHECK SAYS"
          else if !solved && good then "  ← a trace although the check rejects the leaf" else ""
        lines := lines.push s!"  {i}. {verdict}{if row.fuelOut then ", out of fuel" else ""}: \
          {cols}{mark}"
      let summary : String := s!"every solved leaf builds, checks, is non-redundant and \
        realizes its leaf: {yn sound}; leaves that do so although the check rejects them: {extra}"
      let noun := if rows.length == 1 then "leaf" else "leaves"
      let report : String := s!"{rows.length} open {noun}\n\
        {"\n".intercalate lines.toList}\n{summary}"
      throwError report

/-- `solved_summary [fuel] [renaming slot a b]` is `solved_table` with the compiled verdicts
alone: for each open leaf of the search of `certify`, whether the solved check accepts it,
whether a trace is built from it, and whether the compiled witness check of the trace against the
lemma's negation accepts it, the built-in criteria keep it and it realizes the leaf.  It serves
searches with many open leaves, whose kernel checks do not fit the default heartbeats. -/
syntax (name := solvedSummaryStx)
  "solved_summary" (ppSpace num)? (" renaming " ident ppSpace num ppSpace num)? : tactic

elab_rules : tactic
  | `(tactic| solved_summary $[$fuel?]? $[renaming $what? $a? $b?]?) => do
    let fuel := (fuel?.map (·.getNat)).getD 26
    let t ← (← getMainGoal).getType
    let (registry₀, φ) ← match ← readStatement t with
      | .holds (some registry) φ | .holdsNormalized registry φ
      | .holdsNonRedundant registry _ φ => pure (registry, φ)
      | _ => throwError "solved_summary: the goal is no all-traces lemma"
    let sig₀ := (← whnfR (← inferType registry₀)).getAppArgs[0]!
    let ψ := mkApp2 (mkConst ``TraceFormula.neg) sig₀ (← instantiateMVars φ)
    refuteEnterCore none "solved_summary"
    if (← getGoals).isEmpty then throwError "solved_summary: the goal closes when it is entered"
    let g ← getMainGoal
    g.withContext do
      let (sig, registry, _, ctx₀) ← parseInteractiveGoal g
      let refsExpr ← noRefs registry
      let lemmasExpr ← elabLemmas registry none
      let D := (← stepData "solved_table" sig registry).D
      let ctx ← renamedSeed "solved_summary" what? a? b? ctx₀
      let some rows ← evalRows (← mkAppM ``leafRows
          #[registry, refsExpr, D, lemmasExpr, mkNatLit fuel, ctx, ψ])
        | throwError "solved_summary: the search finds a plan"
      let good (row : Row) : Bool :=
        row.unbuilt.isNone && row.checks && row.nonRedundant && row.realizes == "yes"
      let solved := rows.filter (·.failure.isNone)
      let noun := if rows.length == 1 then "leaf" else "leaves"
      throwError "{rows.length} open {noun}, {solved.length} solved; solved leaves whose trace is \
        built, checks, is non-redundant and realizes the leaf (compiled): \
        {(solved.filter good).length}; other leaves that do so: \
        {(rows.filter fun r => r.failure.isSome && good r).length}"

/-- `solved_sweep lo hi [using S] [with lemmas]` runs the search of `certify` on the goal with
every fuel from `lo` to `hi`, and reports, as an error, a line for each: how many leaves it
leaves open, how many the solved check accepts, how many give a trace the kernel accepts as a
violation of the lemma that the criteria keep and that realizes its leaf (the three verdicts of
`solved_table`, by the kernel), and how many of those the check rejects.  A search that is cut
short leaves the leaves of a search in progress open, which a full search never shows: on a
lemma that holds none of them has a trace that violates it, so the check must reject them all.
The last line says whether every solved leaf of the sweep builds, checks, is non-redundant and
realizes its leaf. -/
syntax (name := solvedSweepStx)
  "solved_sweep " num ppSpace num (" using " term)? (" with " term)? : tactic

elab_rules : tactic
  | `(tactic| solved_sweep $lo $hi $[using $refs?]? $[with $lemmas?]?) => do
    let refsStx? := refs?.map (·.raw)
    let lemmasStx? := lemmas?.map (·.raw)
    let t ← (← getMainGoal).getType
    let (registry₀, φ) ← match ← readStatement t with
      | .holds (some registry) φ | .holdsNormalized registry φ
      | .holdsNonRedundant registry _ φ => pure (registry, φ)
      | _ => throwError "solved_sweep: the goal is no all-traces lemma"
    let sig₀ := (← whnfR (← inferType registry₀)).getAppArgs[0]!
    let ψ := mkApp2 (mkConst ``TraceFormula.neg) sig₀ (← instantiateMVars φ)
    refuteEnterCore refsStx? "solved_sweep"
    if (← getGoals).isEmpty then throwError "solved_sweep: the goal closes when it is entered"
    seedWithClause lemmasStx?
    let g ← getMainGoal
    g.withContext do
      let (sig, registry, _, ctx) ← parseInteractiveGoal g
      let refsExpr ← noRefs registry
      let lemmasExpr ← elabLemmas registry lemmasStx?
      let D := (← stepData "solved_table" sig registry
        (← elabUsing sig refsStx?)).D
      -- one line for each run of fuel values with one outcome
      let mut runs : Array (Nat × Nat × String) := #[]
      let mut sound := true
      let mut totals : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
      for fuel in [lo.getNat : hi.getNat + 1] do
        let push := fun (runs : Array (Nat × Nat × String)) (text : String) =>
          match runs.back? with
          | some (a, _, t) => if t == text then runs.pop.push (a, fuel, t)
              else runs.push (fuel, fuel, text)
          | none => runs.push (fuel, fuel, text)
        let some rows ← evalRows (← mkAppM ``leafRows
            #[registry, refsExpr, D, lemmasExpr, mkNatLit fuel, ctx, ψ])
          | runs := push runs "the search finds a plan"
        let mut solved : Nat := 0
        let mut traces : Nat := 0
        let mut extra : Nat := 0
        for row in rows do
          -- the kernel is asked where the compiled check passes
          let (kernel, nonRedundant) ← match row.witness with
            | some w =>
                let wE ← witnessLiteral "solved_sweep" sig registry w
                let kernel ← if row.checks then
                    pure (← kernelAccepts
                      (mkAppN (mkConst ``Witness.check) #[sig, registry, ψ, wE])).1
                  else pure false
                let nonRedundant ← if row.nonRedundant then
                    kernelNonRedundant "solved_sweep" fuel sig registry D wE row
                  else pure false
                pure (kernel, nonRedundant)
            | none => pure (false, false)
          let realized ← if row.realizes == "yes" then
              pure (← kernelRealizes "solved_sweep" fuel sig registry row).1
            else pure false
          let good := row.unbuilt.isNone && kernel && nonRedundant && realized
          if row.failure.isNone then solved := solved + 1
          if good then traces := traces + 1
          if row.failure.isNone && !good then sound := false
          if row.failure.isSome && good then extra := extra + 1
        totals := (totals.1 + rows.length, totals.2.1 + solved, totals.2.2.1 + traces,
          totals.2.2.2 + extra)
        runs := push runs s!"{rows.length} open, {solved} solved, {traces} with a trace, \
          {extra} of them rejected"
      let summary : String := s!"in all: {totals.1} open leaves, {totals.2.1} solved, \
        {totals.2.2.1} with a trace, {totals.2.2.2} of them rejected by the check\n\
        every solved leaf builds, checks, is non-redundant and realizes its leaf: {yn sound}"
      let lines := runs.toList.map fun (a, b, text) =>
        if a == b then s!"  fuel {a}: {text}" else s!"  fuel {a} to {b}: {text}"
      let report : String := s!"{"\n".intercalate lines}\n{summary}"
      throwError report

/-! ## The order of the classes -/

/-- **The construction's verdict on a leaf with the order of preference `prefer`**, with or
without backtracking (`SolvedForm.constructPlacedWith`): `placed` and whether its trace realizes
the leaf under the realization the construction recorded (`realizes`, compiled), or the
refusal. -/
def placementVerdict (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (l : OpenLeaf Sig)
    (cert : SolvedForm.Certificate Sig)
    (prefer : Ctx Sig → SolvedForm.Certificate Sig → List (Nat × Nat))
    (backtrack : Bool) : String :=
  match SolvedForm.constructPlacedWith registry D l.ctx cert prefer backtrack with
  | .error e => s!"refused ({e})"
  | .ok s =>
      let read := readCtx l.ctx
      let cert' := cert.withNodes l.ctx
      let r := s.realization registry l.ctx
        (SolvedForm.valuation registry (SolvedForm.instanceEquations registry read cert' ++ read))
      s!"placed, realizes {realizes registry l.ctx s.steps.reverse r}"

/-- **The rows of the order table**: for each open leaf of the search of `certify` from `ctx`
with `fuel`, the construction's verdict with the leaf's orderings alone as the order of
preference, without and with backtracking, and with the construction's order of preference
(`SolvedForm.defaultPrefer`) without backtracking; `none` when the search finds a plan. -/
def placementRows (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) : Option (List String) :=
  match synthPlanE registry refs D fuel ctx with
  | .ok _ => none
  | .error leaves => some <| leaves.map fun l =>
      match SolvedForm.certificate registry refs l with
      | .error e => s!"the leaf's path does not replay: {e}"
      | .ok cert =>
          let alone := fun (ctx : Ctx Sig) (_ : SolvedForm.Certificate Sig) =>
            SolvedForm.classEdges ctx
          s!"the leaf's orderings alone: {placementVerdict registry D l cert alone false}; \
            with backtracking: {placementVerdict registry D l cert alone true}; the order of \
            preference: {placementVerdict registry D l cert SolvedForm.defaultPrefer false}"

private unsafe def evalStringsImpl (e : Expr) : MetaM (Option (List String)) := do
  evalExpr (Option (List String)) (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``String]]) e

@[implemented_by evalStringsImpl]
private def evalStrings (_e : Expr) : MetaM (Option (List String)) := return none

/-- `placement_table [fuel] [using S]` runs the search of `certify` on the goal, an all-traces
lemma, and reports, as an error, a line for each open leaf: whether the construction gives every
class a time point with the leaf's orderings alone as its order of preference, first without and
then with backtracking, and with its own order of preference without backtracking
(`placementRows`, compiled); where it does, whether its trace realizes the leaf. -/
syntax (name := placementTableStx) "placement_table" (ppSpace num)? (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| placement_table $[$fuel?]? $[using $refs?]?) => do
    let fuel := (fuel?.map (·.getNat)).getD 26
    let refsStx? := refs?.map (·.raw)
    let t ← (← getMainGoal).getType
    match ← readStatement t with
    | .holds (some _) _ | .holdsNormalized _ _ | .holdsNonRedundant _ _ _ => pure ()
    | _ => throwError "placement_table: the goal is no all-traces lemma"
    refuteEnterCore refsStx? "placement_table"
    if (← getGoals).isEmpty then throwError "placement_table: the goal closes when it is entered"
    let g ← getMainGoal
    g.withContext do
      let (sig, registry, _, ctx) ← parseInteractiveGoal g
      let refsExpr ← noRefs registry
      let D := (← stepData "solved_table" sig registry
        (← elabUsing sig refsStx?)).D
      let some rows ← evalStrings (← mkAppM ``placementRows
          #[registry, refsExpr, D, mkNatLit fuel, ctx])
        | throwError "placement_table: the search finds a plan"
      let lines := rows.zipIdx.map fun (row, i) => s!"  {i + 1}. {row}"
      let noun := if rows.length == 1 then "leaf" else "leaves"
      throwError s!"{rows.length} open {noun}\n{"\n".intercalate lines}"

end Tamalean.Test.Search.SolvedCheck
