import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Engine.Search.SolvedCheck

/-!
# The solved check against the trace builder: the harness

The solved check (`SolvedForm.firstFailure`, `Tamalean/Engine/Search/SolvedCheck.lean`) says
when an open leaf of a failed search is solved.  The theorem planned on it says that a solved
leaf has a valid non-redundant trace that realizes it, the one the construction builds
(`SolvedForm.build`).  Nothing of that is proved yet.  This module confronts the two on a leaf:
`solved_table` runs the search of `certify` on a lemma and prints, for every leaf it leaves
open,

* **solved**: whether the check accepts the leaf, and the first condition it fails if not;
* **builds**: whether the construction builds a trace from it;
* **checks**: whether the kernel accepts the witness check of that trace against the lemma's
  negation (`Witness.check`, evaluated by the kernel's reducer on the trace as a literal term,
  as `certify` has it evaluated before it reports an attack);
* **non-redundant**: whether the built-in redundancy criteria keep the trace
  (`Witness.nonRedundantB`, with the data of the model's criteria);
* **realizes**: whether the trace realizes the leaf: the construction's valuation
  (`SolvedForm.valuation`, of the leaf's context with the equations that make the instances of
  one step agree, `SolvedForm.instanceEquations`) and some time points satisfy every constraint
  of the leaf's context, as `Constraint.holds` reads them (`realizes`).

A leaf the check accepts must have all four: the table's last line says whether that holds, and
a pinned table fails when it does not.  The converse does not hold, and the table marks the
leaves that give a trace although the check rejects them.

**The evaluator** (`holdsB`) decides a constraint on a witness, clause by clause as
`Constraint.holds` states it: a formula by the witness evaluator (`TraceEval.evalG`, which is
proved sound), the others on the states of the replay.  It is test code: nothing is proved about
it.  **The time points** are searched for (`timePoints`): a class of slots with a step can only
be at a step of its rule that logs its actions and has its premises, a class without one at a
cut where the state holds its facts; the search tries each class at each such position, earliest
first, under the orderings between them, and the evaluator then decides every constraint of the
context at the points found.  So a "yes" is the evaluator's, whatever the search does, and a
"no" means that no assignment of time points within the search's budget satisfies the context
under the leaf's valuation.
-/

namespace Tamalean.Test.Search.SolvedCheck

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature}

/-! ## A constraint, decided on a witness -/

/-- The states of the replay of a witness from `s`: before each step, and after the last. -/
def statesFrom (registry : GRuleRegistry Sig) : StateD Sig → List (StepD Sig) → List (StateD Sig)
  | s, [] => [s]
  | s, st :: sts =>
      s :: match registry.rules[st.rule]? with
        | some r =>
            match fireD registry.theory s r st.valuation with
            | some s' => statesFrom registry s' sts
            | none => []
        | none => []

/-- A witness with what the evaluator reads of it: its states and its labels. -/
structure Replay (Sig : GProtocolSignature) where
  steps : List (StepD Sig)
  states : List (StateD Sig)
  labels : Labels Sig

/-- The replay of a witness. -/
def Replay.of (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : Replay Sig :=
  ⟨w, statesFrom registry ⟨[], []⟩ w, labelsD registry w⟩

/-- The state after the first `k` steps (after all of them, for a `k` beyond the trace). -/
def Replay.stateAt (r : Replay Sig) (k : Nat) : StateD Sig :=
  (r.states[min k r.steps.length]?).getD ⟨[], []⟩

/-- **A constraint, decided on a witness** under `tv` and `iv`, as `Constraint.holds` reads it:
a formula by the witness evaluator (`none` where that does not decide it), a state fact on the
state before the step at its time point, and what a step has (its rule, a premise, a
conclusion) on the step at its time point.  The statement that no step lies between two slots
(`Constraint.adjacent`, `∀ #k. ¬(#a < #k) ∨ ¬(#k < #b)`) quantifies over time points with no
action to bound them, which the witness evaluator does not decide; it says that `#b` is at most
one after `#a`, and is decided so. -/
def holdsB (registry : GRuleRegistry Sig) (r : Replay Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) : Constraint Sig → Option Bool
  | .formula φ =>
      match adjEdges [Constraint.formula φ] with
      | [(a, b)] => some (decide (iv b ≤ iv a + 1))
      | _ => evalG registry.theory r.labels φ tv iv
  | .termCondition c => some (condB registry.theory tv c)
  | .factInState F s =>
      let st := r.stateAt (iv s)
      let f := F.evalT registry.theory tv
      some (st.linear.contains f || st.persistent.contains f)
  | .frPremise n s => atStep s fun R ρ =>
      (linearOf (premisesOf registry.theory R ρ)).contains
        ((GFactPattern.Fr n).evalT registry.theory tv)
  | .premiseAt F s => atStep s fun R ρ =>
      (premisesOf registry.theory R ρ).contains (F.evalT registry.theory tv)
  | .conclusionAt F s => atStep s fun R ρ =>
      (conclusionsOf registry.theory R ρ).contains (F.evalT registry.theory tv)
  | .ruleAt R' s => atStep s fun R _ => decide (R = R')
where
  /-- A test of the step at the time point of `#s`, false beyond the trace. -/
  atStep (s : TimeMetaId) (test : GLawfulProtocolRule Sig → Sig.TermValuation → Bool) :
      Option Bool :=
    some <| match r.steps[iv s]? with
      | some st =>
          match registry.rules[st.rule]? with
          | some R => test R st.valuation
          | none => false
      | none => false

/-! ## Time points -/

/-- The slots a constraint has free. -/
def freeSlots : Constraint Sig → List TimeMetaId
  | .formula φ => φ.freeTimeMetas
  | c => c.timeMetas

/-- The time points of the classes: a class (its least slot) with its position. -/
abbrev Points := List (Nat × Nat)

/-- The time valuation of an assignment of the classes `cls`. -/
def ivOf (cls : List (Nat × Nat)) (pts : Points) : TimeValuation :=
  fun s => ((pts.find? (·.1 == classRep cls s.val)).map (·.2)).getD 0

/-- The search for time points: the classes left, each with the positions it can be at; the
constraints with two free slots, checked as soon as both have a point; and the test of a full
assignment.  `budget` bounds the assignments tried. -/
partial def assign (cls : List (Nat × Nat)) (binary : List (List Nat × (TimeValuation → Bool)))
    (final : TimeValuation → Bool) :
    List (Nat × List Nat) → Points → StateM Nat (Option Points)
  | [], pts => do
      modify (· - 1)
      return if final (ivOf cls pts) then some pts else none
  | (c, cands) :: rest, pts => do
      for k in cands do
        if (← get) == 0 then return none
        let pts' := (c, k) :: pts
        let ok := binary.all fun (cs, test) =>
          !cs.contains c || !cs.all (fun d => pts'.any (·.1 == d)) || test (ivOf cls pts')
        if ok then
          if let some found ← assign cls binary final rest pts' then return some found
      return none

/-- **The time points of a leaf on a witness**, if the search finds some: positions for the
classes of the context's slots at which the evaluator finds every constraint of the context
true, under `tv`.  A class is tried at the positions where the constraints with one free slot
hold (a step of its rule with its premises and actions, a cut where the state holds its facts),
earliest first, in the order of the layout. -/
def timePoints (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (w : List (StepD Sig))
    (tv : Sig.TermValuation) : Option Points :=
  let r := Replay.of registry w
  let cls := slotClasses ctx
  let rep := fun (s : TimeMetaId) => classRep cls s.val
  let reps := ((ctx.flatMap freeSlots).map rep).eraseDups
  let order := SolvedForm.layoutOrder reps (SolvedForm.classEdges ctx)
  let order := order ++ reps.filter (!order.contains ·)
  -- the constraints by the classes of their free slots
  let keyed := ctx.map fun c => (((freeSlots c).map rep).eraseDups, c)
  let holds := fun (c : Constraint Sig) (iv : TimeValuation) =>
    holdsB registry r tv iv c == some true
  let positions := List.range (w.length + reps.length + 2)
  let cands := order.map fun c =>
    let unary := keyed.filter fun (cs, _) => cs == [c]
    (c, positions.filter fun k => unary.all fun (_, x) => holds x (fun _ => k))
  let binary := (keyed.filter fun (cs, _) => cs.length ≥ 2).map fun (cs, x) => (cs, holds x)
  let final := fun (iv : TimeValuation) => ctx.all fun c => holds c iv
  ((assign cls binary final cands []).run 20000).1

/-- **Whether a witness realizes a leaf**, in a word: `yes` when time points are found at which
every constraint of the context `ctx` holds under the construction's valuation, that of `read`,
the context as the construction reads it; else `no`, with the first constraint that fails
wherever its class is placed, or that fails at the points the orderings alone give. -/
def realizes (registry : GRuleRegistry Sig) (ctx read : Ctx Sig) (w : List (StepD Sig)) :
    String :=
  let tv := SolvedForm.valuation registry read
  match timePoints registry ctx w tv with
  | some _ => "yes"
  | none =>
      let r := Replay.of registry w
      let cls := slotClasses ctx
      let positions := List.range (w.length + ctx.length + 2)
      -- a constraint with one free slot that holds nowhere
      let nowhere := ctx.find? fun c =>
        ((freeSlots c).map fun s => classRep cls s.val).eraseDups.length ≤ 1 &&
          positions.all fun k => holdsB registry r tv (fun _ => k) c != some true
      match nowhere with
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
          s!"no ({what} holds at no time point)"
      | none => "no (no time points satisfy the orderings)"

/-! ## The table -/

/-- A leaf, confronted: whether its path ran out of fuel, the first condition of the solved
check it fails (none: it is solved), why the construction builds no trace from it (none: it
builds one), and for the trace the compiled verdicts of the witness check and of the criteria,
whether it realizes the leaf, and the trace, encoded, for the kernel. -/
structure Row where
  fuelOut : Bool
  failure : Option String
  unbuilt : Option String
  checks : Bool := false
  nonRedundant : Bool := false
  realizes : String := ""
  witness : Option WitnessD := none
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
        let failure := (SolvedForm.leafFailure registry refs D seeded l).map
          (failureText pr raw l.ctx)
        -- the context as the construction reads it
        let read := match SolvedForm.certificate registry refs l with
          | .ok cert => SolvedForm.instanceEquations l.ctx cert ++ l.ctx
          | .error _ => l.ctx
        match SolvedForm.build registry refs D l with
        | .error e => { fuelOut := l.fuelOut, failure, unbuilt := some e }
        | .ok (w, _) =>
            { fuelOut := l.fuelOut, failure, unbuilt := none
              checks := Witness.check registry ψ w
              nonRedundant := nonRedundantB registry D w
              realizes := realizes registry l.ctx read w
              witness := encodeWitness w }

open Lean Meta Elab Tactic Tamalean.Core.Refutation.Interactive

private unsafe def evalRowsImpl (e : Expr) : MetaM (Option (List Row)) := do
  evalExpr (Option (List Row)) (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``Row]]) e

@[implemented_by evalRowsImpl]
private def evalRows (_e : Expr) : MetaM (Option (List Row)) := return none

private def yn (b : Bool) : String := if b then "yes" else "no"

/-- `solved_table [fuel] [using refs] [with lemmas]` runs the search of `certify` on the goal, an
all-traces lemma, and reports, as an error, a line for each open leaf: whether the solved check
accepts it, whether a trace is built from it, whether the kernel accepts the witness check of
that trace against the lemma's negation, whether the built-in criteria keep the trace, and
whether the trace realizes the leaf.  The last line says whether every solved leaf has all
four. -/
syntax (name := solvedTableStx)
  "solved_table" (ppSpace num)? (" using " term)? (" with " term)? : tactic

elab_rules : tactic
  | `(tactic| solved_table $[$fuel?]? $[using $refs?]? $[with $lemmas?]?) => do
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
      let (sig, registry, _, ctx) ← parseInteractiveGoal g
      let refsExpr ← elabRefs registry refsStx?
      let lemmasExpr ← elabLemmas registry lemmasStx?
      let D ← searchCriteria
      let some rows ← evalRows (← mkAppM ``leafRows
          #[registry, refsExpr, D, lemmasExpr, mkNatLit fuel, ctx, ψ])
        | throwError "solved_table: the search finds a plan"
      let mut lines : Array String := #[]
      let mut sound := true
      let mut extra : Nat := 0
      let mut i : Nat := 0
      for row in rows do
        i := i + 1
        -- the kernel's verdict on the witness check
        let kernel ← match row.witness with
          | some w =>
              let wE ← witnessLiteral "solved_table" sig registry w
              let (ok, _) ← kernelAccepts
                (mkAppN (mkConst ``Witness.check) #[sig, registry, ψ, wE])
              unless ok == row.checks do
                throwError "solved_table: leaf {i}: the kernel and the compiled witness check \
                  disagree"
              pure ok
          | none => pure false
        let solved := row.failure.isNone
        let good := row.unbuilt.isNone && kernel && row.nonRedundant && row.realizes == "yes"
        if solved && !good then sound := false
        if !solved && good then extra := extra + 1
        let cols := match row.unbuilt with
          | some e => s!"builds no ({e})"
          | none => s!"builds yes, checks {yn kernel}, non-redundant {yn row.nonRedundant}, \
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

/-- `solved_sweep lo hi [using refs] [with lemmas]` runs the search of `certify` on the goal with
every fuel from `lo` to `hi`, and reports, as an error, a line for each: how many leaves it
leaves open, how many the solved check accepts, how many give a trace the kernel accepts as a
violation of the lemma that the criteria keep and that realizes its leaf, and how many of those
the check rejects.  A search that is cut short leaves the leaves of a search in progress open,
which a full search never shows: on a lemma that holds none of them has a trace that violates
it, so the check must reject them all.  The last line says whether every solved leaf of the
sweep builds, checks, is non-redundant and realizes its leaf. -/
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
      let refsExpr ← elabRefs registry refsStx?
      let lemmasExpr ← elabLemmas registry lemmasStx?
      let D ← searchCriteria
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
          let kernel ← match row.witness with
            | some w =>
                if row.checks then
                  let wE ← witnessLiteral "solved_sweep" sig registry w
                  pure (← kernelAccepts
                    (mkAppN (mkConst ``Witness.check) #[sig, registry, ψ, wE])).1
                else pure false
            | none => pure false
          let good := row.unbuilt.isNone && kernel && row.nonRedundant && row.realizes == "yes"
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

end Tamalean.Test.Search.SolvedCheck
