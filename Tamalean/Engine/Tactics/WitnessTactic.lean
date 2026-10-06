import Tamalean.Engine.Tactics.RefutationTactic
import Tamalean.Engine.Search.WitnessDiagnosis

/-!
# `witness w`: an exists-trace lemma or an attack, by a witness trace

`witness w` proves

* an exists-trace lemma: `ModuloTheory.Sat registry φ` (a frontend `exists-trace` lemma),
  `TraceFormula.SatE (registry.rules) E φ` with `E` the registry's equations, or the checker's
  `TraceFormula.Sat registry φ`, by a witness that satisfies `φ`;
* the negation of an all-traces lemma: `¬ ModuloTheory.Holds registry φ` (a `tamarinProperty`),
  `¬ TraceFormula.HoldsE …` or `¬ TraceFormula.Holds registry φ`, by a witness that violates
  `φ`: an attack;

and their named abbreviations, which it unfolds.  The witness `w : List (Witness.StepD Sig)`
lists the trace's steps: a rule (by its index in the registry, or by name through
`Witness.ofNamed`) and the values of its parameters.

The proof is `Witness.sat_of_check` (or one of its corollaries) applied to `Eq.refl true`, whose
type `Witness.check registry φ w = true` makes the kernel, and only the kernel, evaluate the check:
the replay of the steps, the uniqueness of their fresh names, and the formula on their labels.
Nothing else enters the proof term.  Before that, the tactic runs the same check compiled
(`diagnose`), so that a witness that fails is reported with the reason, where it fails: the step
that cannot fire and the premise it misses, the fresh name generated twice, the subformula that is
false, or the quantifier the evaluator does not decide.  Steps are numbered from 0, as the
positions of the trace.  The diagnosis is untrusted: it words the error message and nothing else.

`certify` proves the same goals (`witnessGoal?`) by a trace it builds itself, from an open leaf
of its search (`SolvedForm.lean`), and closes them as `witness` does (`closeWithWitness`).
-/

namespace Tamalean.Core.Witness.Tactic

open Lean Meta Elab Tactic Tamalean.Core

/-- The goals `witness` proves. -/
structure WitnessGoal where
  /-- The registry, and its `ModuloTheory` instance for a statement modulo the equations. -/
  registry : Expr
  inst? : Option Expr
  /-- The formula: the lemma's for `Sat`, the lemma's negation for `¬ Holds`. -/
  formula : Expr
  /-- The goal is `¬ Holds`: the witness is an attack. -/
  attack : Bool

/-- Unfold the head of `e` until it is one of `heads`, or nothing unfolds. -/
partial def exposeAt (heads : List Name) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if heads.any e.isAppOf then return e
  match ← unfoldDefinition? e with
  | some e' => exposeAt heads e'
  | none => return e

/-- The registry `rules` are the rules of, with its `ModuloTheory` instance, provided the
equations `E` are its equations. -/
private def registryOfRules? (rules E : Expr) : MetaM (Option (Expr × Expr)) := do
  let rules ← whnfR rules
  unless rules.isAppOfArity ``GRuleRegistry.rules 2 do return none
  let registry := rules.getAppArgs[1]!
  let some inst ← synthInstance? (← mkAppM ``ModuloTheory #[registry]) | return none
  let eqs ← mkAppOptM ``ModuloTheory.equations #[none, some registry, some inst]
  unless ← isDefEq E eqs do return none
  return some (registry, inst)

private def satHeads : List Name :=
  [`Tamalean.Core.ModuloTheory.Sat, `Tamalean.Core.TraceFormula.SatE, `Tamalean.Core.TraceFormula.Sat]

private def holdsHeads : List Name :=
  [`Tamalean.Core.ModuloTheory.Holds, `Tamalean.Core.TraceFormula.HoldsE, `Tamalean.Core.TraceFormula.Holds]

/-- Read an exists-trace statement, or an all-traces one, at the head of `e`. -/
private def readLemma? (heads : List Name) (e : Expr) : MetaM (Option (Expr × Option Expr × Expr)) := do
  let e ← exposeAt heads e
  let args := e.getAppArgs
  if e.isAppOfArity heads[0]! 4 then
    return some (args[1]!, some args[2]!, args[3]!)
  if e.isAppOfArity heads[1]! 4 then
    return (← registryOfRules? args[1]! args[2]!).map fun (r, i) => (r, some i, args[3]!)
  if e.isAppOfArity heads[2]! 3 then
    return some (args[1]!, none, args[2]!)
  return none

/-- **The goal, if `witness` proves it**: an exists-trace lemma, or the negation of an
all-traces lemma. -/
def witnessGoal? (t : Expr) : MetaM (Option WitnessGoal) := do
  let t ← exposeAt (``Not :: satHeads) t
  if t.isAppOfArity ``Not 1 then
    let some (registry, inst?, φ) ← readLemma? holdsHeads t.appArg! | return none
    let sig := (← whnfR (← inferType registry)).getAppArgs[0]!
    return some { registry, inst?, formula := mkApp2 (mkConst ``TraceFormula.neg) sig φ,
                  attack := true }
  let some (registry, inst?, φ) ← readLemma? satHeads t | return none
  return some { registry, inst?, formula := φ, attack := false }

private unsafe def evalStringImpl (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

@[implemented_by evalStringImpl]
private def evalString (_e : Expr) : MetaM String :=
  return ""

/-- **Close the goal `g`, which `goal` reads, by the witness `w`**, a closed term: the proof is
the soundness of the witness check applied to `Eq.refl true`, whose type
`check registry φ w = true` makes the kernel, and only the kernel, evaluate the check. -/
def closeWithWitness (g : MVarId) (goal : WitnessGoal) (sig w : Expr) : MetaM Unit := do
  let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pf := match goal.inst?, goal.attack with
    | some inst, false => mkAppN (mkConst `Tamalean.Core.ModuloTheory.sat_of_witness)
        #[sig, goal.registry, inst, goal.formula, w, hchk]
    | some inst, true => mkAppN (mkConst `Tamalean.Core.ModuloTheory.not_holds_of_witness)
        #[sig, goal.registry, inst, goal.formula.appArg!, w, hchk]
    | none, false => mkAppN (mkConst `Tamalean.Core.Witness.sat_of_check)
        #[sig, goal.registry, goal.formula, w, hchk]
    | none, true => mkAppN (mkConst `Tamalean.Core.Witness.not_holds_of_check)
        #[sig, goal.registry, goal.formula.appArg!, w, hchk]
  g.assign pf

/-- `witness w`: close the goal by the witness `w`, checked by the kernel. -/
def witnessCore (wStx : Syntax) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let some goal ← witnessGoal? t
      | throwError "witness: the goal is neither an exists-trace lemma (`ModuloTheory.Sat`, \
          `TraceFormula.Sat`) nor the negation of an all-traces lemma (`¬ ModuloTheory.Holds`, \
          `¬ TraceFormula.Holds`){indentExpr t}"
    let sig := (← whnfR (← inferType goal.registry)).getAppArgs[0]!
    let stepTy ← mkAppM ``List #[mkApp (mkConst ``StepD) sig]
    let w ← Term.elabTermEnsuringType wStx stepTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let w ← instantiateMVars w
    if w.hasExprMVar || w.hasFVar then
      throwError "witness: the witness must be a closed term, but it mentions local hypotheses \
        or metavariables:{indentExpr w}"
    -- the same check, compiled, only for the error message
    let report ← try evalString (mkAppN (mkConst ``diagnose) #[sig, goal.registry, goal.formula, w])
      catch _ => pure ""
    unless report.isEmpty do
      throwError "witness: {if goal.attack then "the trace is no attack" else
        "the trace is no witness"}: {report}"
    closeWithWitness g goal sig w
    replaceMainGoal []

/-- `witness w` — prove an exists-trace lemma (`Sat`) by a trace that satisfies it, or refute an
all-traces lemma (`¬ Holds`) by a trace that violates it.  `w : List (Witness.StepD Sig)` lists
the trace's steps, each a rule and the values of its parameters (`Witness.ofNamed registry
[("fr", [~0]), …]` names the rules).  The kernel checks the replay, the fresh names and the
formula, by evaluation. -/
syntax (name := witnessStx) "witness " term : tactic

@[tactic witnessStx] def evalWitness : Tactic := fun stx => do
  match stx with
  | `(tactic| witness $w) => witnessCore w
  | _ => throwUnsupportedSyntax

end Tamalean.Core.Witness.Tactic
