module

public import Tamalean.Engine.Tactics.RefutationTactic
public import Tamalean.Engine.Search.WitnessDiagnosis
public meta import Tamalean.Engine.Tactics.RefutationTactic
public meta import Tamalean.Engine.Search.WitnessDiagnosis

/-!
# `witness w`: an exists-trace lemma or an attack, by a witness trace

`witness w` proves

* an exists-trace lemma: `ModuloTheory.Sat registry φ`,
  `TraceFormula.SatE (registry.rules) E φ` with `E` the registry's equations, or the checker's
  `TraceFormula.Sat registry φ`, by a witness that satisfies `φ`;
* the negation of an all-traces lemma: `¬ ModuloTheory.Holds registry φ`,
  `¬ TraceFormula.HoldsE …` or `¬ TraceFormula.Holds registry φ`, by a witness that violates
  `φ`: an attack;

and their named abbreviations, which it unfolds.  The witness `w : List (Witness.StepD Sig)`
lists the trace's steps: a rule (by its index in the registry, or by name through
`Witness.ofNamed`) and the values of its parameters.

The registry is any registry.  For a lemma the frontend states (a `tamarinProperty`, a lemma the
`.spthy` reader read) it is the model's full registry, `registry.withDestructorConstructions`,
whose attacker also applies destructors: the registry's rules keep their indices in it, so a
witness written against the registry (`Witness.ofNamed registry …`) is one against it, and a
witness may also use its destructor constructions.

The proof is `Witness.sat_of_check` (or one of its corollaries) applied to `Eq.refl true`, whose
type `Witness.check registry φ w = true` makes the kernel, and only the kernel, evaluate the check:
the replay of the steps, the uniqueness of their fresh names, and the formula on their labels.
Nothing else enters the proof term.  Before that, the tactic runs the same check compiled
(`diagnose`), so that a witness that fails is reported with the reason, where it fails: the step
that cannot fire and the premise it misses, the fresh name generated twice, the subformula that is
false, or the quantifier the evaluator does not decide.  Steps are numbered from 0, as the
positions of the trace.  The diagnosis is untrusted: it words the error message and nothing else.

`certify` proves the same goals (`witnessGoal?`) by a trace it builds itself, from an open leaf
of its search (`SolvedForm.lean`), and closes them as `witness` does (`closeWithWitness`).  It
also proves their counterparts over non-redundant traces (`nonRedundantGoal?`): over the built-in
criteria, which `Witness.nonRedundantB` decides, the trace must be one they keep, and the kernel
then evaluates them on the witness too (`closeWithNonRedundantWitness`); over other criteria, the
formula bridgeable, any trace of the model will do, and the bridge takes it to the traces they
keep (`closeWithBridgedWitness`, `keptBy`).  `witness` does not take those.
-/

public meta section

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
  /-- The criteria, for a goal over non-redundant traces (`nonRedundantGoal?`): the witness's
  trace must be one they keep. -/
  criteria? : Option Expr := none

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

private def satNonRedundantHeads : List Name :=
  [`Tamalean.Core.ModuloTheory.SatNonRedundant, `Tamalean.Core.TraceFormula.SatNonRedundant]

private def holdsNonRedundantHeads : List Name :=
  [`Tamalean.Core.ModuloTheory.HoldsNonRedundant, `Tamalean.Core.TraceFormula.HoldsNonRedundant]

/-- Read a statement over non-redundant traces at the head of `e`: over the model's criteria
(`heads[0]`), or over explicit ones (`heads[1]`).  Returns the registry, the criteria and the
formula. -/
private def readNonRedundant? (heads : List Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let e ← exposeAt heads e
  let args := e.getAppArgs
  if e.isAppOfArity heads[0]! 5 then
    let R ← mkAppOptM `Tamalean.Core.HasRedundancyCriteria.criteria
      #[none, some args[1]!, some args[3]!]
    return some (args[1]!, R, args[4]!)
  if e.isAppOfArity heads[1]! 4 then
    return some (args[1]!, args[2]!, args[3]!)
  return none

/-- **The goal, if a trace the criteria keep proves it**: an exists-trace lemma over
non-redundant traces (`ModuloTheory.SatNonRedundant registry φ`,
`TraceFormula.SatNonRedundant registry R φ`), or the negation of an all-traces lemma over them
(`¬ ModuloTheory.HoldsNonRedundant registry φ`, `¬ TraceFormula.HoldsNonRedundant registry R φ`).
`certify` proves these goals, by a trace it builds; `witness` does not take them. -/
def nonRedundantGoal? (t : Expr) : MetaM (Option WitnessGoal) := do
  let t ← exposeAt (``Not :: satNonRedundantHeads) t
  if t.isAppOfArity ``Not 1 then
    let some (registry, R, φ) ← readNonRedundant? holdsNonRedundantHeads t.appArg! | return none
    let sig := (← whnfR (← inferType registry)).getAppArgs[0]!
    return some { registry, inst? := none, formula := mkApp2 (mkConst ``TraceFormula.neg) sig φ,
                  attack := true, criteria? := some R }
  let some (registry, R, φ) ← readNonRedundant? satNonRedundantHeads t | return none
  return some { registry, inst? := none, formula := φ, attack := false, criteria? := some R }

/-- Proofs by `rfl` of the first `n` premises of `ty`, each an equation whose sides are
definitionally equal and mention no earlier binder; `none` where one is not. -/
private def rflPremises : Nat → Expr → MetaM (Option (Array Expr))
  | 0, _ => return some #[]
  | n + 1, .forallE _ dom body _ => do
      let some (_, lhs, rhs) := dom.eq? | return none
      if dom.hasLooseBVars then return none
      unless ← isDefEq lhs rhs do return none
      let pf ← mkEqRefl rhs
      return (← rflPremises n body).map (#[pf] ++ ·)
  | _ + 1, _ => return none

/-- **The proof that the criteria `R` keep the trace of a witness**, as a function of the witness
`w`: a proof of `R.NonRedundant (traceOfD registry w)`.  There is one when `R` are the built-in
criteria without normal construction (`Builtin.criteria registry heads fresh order`) and the
checker's evidence for them is the built-in one: `Builtin.nonRedundant_of_nonRedundantB`, whose
premise `Witness.nonRedundantB registry D w = true`, for the data `D` the search runs with, is
`Eq.refl true`, which the kernel evaluates.  The theorem's other premises say that `D` is the
data of those criteria; they hold by `rfl`, and are checked here, before any search.  These are
the criteria `Witness.nonRedundantB` decides entirely.  So does it decide the criteria with normal
deduction on a model without theory symbols (`Builtin.deductionOrderFreshCriteria` with the
theory that has none, `DeductionOrder.Requirements.ofEmpty`):
`Builtin.deductionOrderFresh_nonRedundant_of_nonRedundantB`, whose premises on the theory hold by
`rfl` there.

For other criteria this is why there is none: a model over Diffie-Hellman or xor, whose
criteria include normal construction (with deconstruction at the first argument of a commutative
symbol on top, `Builtin.withCommutative`, or with normal deduction too,
`Builtin.deductionCriteria`, `Builtin.deductionOrderCriteria` and
`Builtin.deductionOrderFreshCriteria`), a model over multiset union, whose criteria include union
elements (`Builtin.unionCriteria`: `Witness.nonRedundantB` does not decide that criterion), and
criteria of a model's own. -/
def builtinKeeps? (sig registry R : Expr) : MetaM (Except String (Expr → Expr)) := do
  -- the model's criteria are its instance's: unfold instances, and not `Builtin.criteria`
  let R' ← whnfI R
  if R'.isAppOf `Tamalean.Core.Builtin.unionCriteria then
    return .error "these criteria include union elements (a model over multiset union), which \
      that check does not decide"
  -- the criteria with normal deduction on a model without theory symbols: the check decides
  -- them, where the theory's symbols and its declared symbols are none
  if R'.isAppOfArity `Tamalean.Core.Builtin.deductionOrderFreshCriteria 5 then
    let args := R'.getAppArgs
    let D ← Refutation.Checker.criteriaData R
    let thm := mkAppN
      (mkConst `Tamalean.Core.Builtin.deductionOrderFresh_nonRedundant_of_nonRedundantB)
      #[sig, registry, args[2]!, args[3]!, args[4]!, D]
    if let .forallE _ _ premises _ ← inferType thm then
      if let some side ← rflPremises 7 premises then
        let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        return .ok fun w => mkAppN (mkApp thm w) (side.push hchk)
    -- the data are the criteria's own, so a premise fails because the theory has symbols
    return .error "these criteria include normal construction and normal deduction at the \
      symbols of a theory (a model over Diffie-Hellman or xor), which that check does not decide"
  if R'.isAppOf `Tamalean.Core.Builtin.withCommutative ||
      R'.isAppOf `Tamalean.Core.Builtin.deductionCriteria ||
      R'.isAppOf `Tamalean.Core.Builtin.deductionOrderCriteria ||
      R'.isAppOf `Tamalean.Core.Builtin.deductionOrderFreshCriteria then
    return .error "these criteria include normal construction (a model over Diffie-Hellman or \
      xor)"
  unless R'.isAppOfArity `Tamalean.Core.Builtin.criteria 6 do
    return .error "these criteria are not the built-in ones"
  let args := R'.getAppArgs
  let (heads, fresh, order) := (args[2]!, args[3]!, args[4]!)
  unless (← whnfR args[5]!).isAppOf ``Option.none do
    return .error "these criteria include normal construction (a model over Diffie-Hellman or \
      xor)"
  let D ← Refutation.Checker.criteriaData R
  let thm := mkAppN (mkConst `Tamalean.Core.Builtin.nonRedundant_of_nonRedundantB)
    #[sig, registry, heads, fresh, order, D]
  -- past the witness, the premises that say `D` is the data of the built-in criteria: three
  -- equations, by `rfl`, and two implications between equal conditions, by `id`
  let .forallE _ _ premises _ ← inferType thm
    | throwError "certify: unexpected shape of `Builtin.nonRedundant_of_nonRedundantB`"
  let mut ty := premises
  let mut side : Array Expr := #[]
  for k in [0:5] do
    let .forallE _ dom body _ := ty
      | throwError "certify: unexpected shape of `Builtin.nonRedundant_of_nonRedundantB`"
    if dom.hasLooseBVars then
      throwError "certify: unexpected shape of `Builtin.nonRedundant_of_nonRedundantB`"
    let (lhs, rhs, pf) ← if k < 3 then do
        let some (_, lhs, rhs) := dom.eq?
          | throwError "certify: unexpected shape of `Builtin.nonRedundant_of_nonRedundantB`"
        pure (lhs, rhs, ← mkEqRefl rhs)
      else do
        let .forallE _ a b _ := dom
          | throwError "certify: unexpected shape of `Builtin.nonRedundant_of_nonRedundantB`"
        let (some (_, lhs, _), some (_, rhs, _)) := (a.eq?, b.eq?)
          | throwError "certify: unexpected shape of `Builtin.nonRedundant_of_nonRedundantB`"
        pure (lhs, rhs, Expr.lam `h a (.bvar 0) .default)
    unless ← isDefEq lhs rhs do
      return .error "the checker's evidence for these criteria is not the built-in one \
        (`Builtin.evidence`)"
    side := side.push pf
    ty := body
  let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  return .ok fun w => mkAppN (mkApp thm w) (side.push hchk)

/-- How a trace proves a goal over the traces the criteria `R` keep. -/
inductive KeptBy where
  /-- `Witness.nonRedundantB` decides `R`: the proof that they keep the witness's trace, as a
  function of the witness (`builtinKeeps?`). -/
  | criteria (keeps : Expr → Expr)
  /-- It does not, and the formula is bridgeable: `hb : φ.bridgeableB = true`.  The bridge takes
  the witness, a trace of the model, to the traces `R` keep, whether they keep it or not. -/
  | bridge (hb : Expr)

/-- **How a trace proves a goal over the traces the criteria `R` keep**, with formula `φ` (the
lemma's, for its negation): with the proof that they keep it, where `Witness.nonRedundantB`
decides them (`builtinKeeps?`), and else through the bridge, where `φ` is bridgeable
(`Witness.satNonRedundant_of_check_of_bridgeable`,
`Witness.not_holdsNonRedundant_of_check_of_bridgeable`).  Where neither applies the goal is
refused, here, before any search, with both reasons. -/
def keptBy (sig registry R φ : Expr) : MetaM KeptBy := do
  match ← builtinKeeps? sig registry R with
  | .ok keeps => return .criteria keeps
  | .error why =>
      match ← Refutation.Checker.bridgeableProof? φ with
      | .ok hb => return .bridge hb
      | .error whyBridge => throwError "certify: a trace proves a statement over non-redundant \
          traces only with a proof that the criteria keep it, and `certify` has one for the \
          built-in criteria without normal construction alone \
          (`Builtin.nonRedundant_of_nonRedundantB`): {why}.  Nor does the bridge to the traces \
          any criteria keep apply, which needs no such proof: {whyBridge}.\n\
          Over every trace a trace suffices (`ModuloTheory.Sat registry φ`, \
          `¬ ModuloTheory.Holds registry φ`); or prove in Lean that the criteria keep the trace \
          (`Witness.satNonRedundant_of_check`, `Witness.not_holdsNonRedundant_of_check`)."

/-- **Close the goal `g` over non-redundant traces, which `goal` reads, by the witness `w`**:
`Witness.satNonRedundant_of_check`, or `Witness.not_holdsNonRedundant_of_check`, applied to the
witness check, which is `Eq.refl true` as in `closeWithWitness`, and to `keeps`, the proof that
the criteria `R` keep the witness's trace (`builtinKeeps?`).  The kernel evaluates both. -/
def closeWithNonRedundantWitness (g : MVarId) (goal : WitnessGoal) (sig R w keeps : Expr) :
    MetaM Unit := do
  let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pf := if goal.attack then
      mkAppN (mkConst `Tamalean.Core.Witness.not_holdsNonRedundant_of_check)
        #[sig, goal.registry, R, goal.formula.appArg!, w, hchk, keeps]
    else
      mkAppN (mkConst `Tamalean.Core.Witness.satNonRedundant_of_check)
        #[sig, goal.registry, R, goal.formula, w, hchk, keeps]
  g.assign pf

/-- **Close the goal `g` over non-redundant traces, which `goal` reads, by the witness `w`,
through the bridge**: `Witness.satNonRedundant_of_check_of_bridgeable`, or
`Witness.not_holdsNonRedundant_of_check_of_bridgeable`, applied to the witness check, which is
`Eq.refl true` as in `closeWithWitness`, and to `hb`, the proof that the formula is bridgeable
(`keptBy`).  The kernel evaluates both; nothing is asked of the criteria `R` on the trace. -/
def closeWithBridgedWitness (g : MVarId) (goal : WitnessGoal) (sig R w hb : Expr) :
    MetaM Unit := do
  let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let pf := if goal.attack then
      mkAppN (mkConst `Tamalean.Core.Witness.not_holdsNonRedundant_of_check_of_bridgeable)
        #[sig, goal.registry, R, goal.formula.appArg!, w, hchk, hb]
    else
      mkAppN (mkConst `Tamalean.Core.Witness.satNonRedundant_of_check_of_bridgeable)
        #[sig, goal.registry, R, goal.formula, w, hchk, hb]
  g.assign pf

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

/-- **Why the trace `w` is no witness of `goal`**, or no attack on it: the witness check,
compiled, says which step cannot fire or which part of the formula fails (`diagnose`); empty where
the check passes.  For error messages only: the kernel decides the check. -/
def witnessReport (goal : WitnessGoal) (sig w : Expr) : MetaM String :=
  try evalString (mkAppN (mkConst ``diagnose) #[sig, goal.registry, goal.formula, w])
  catch _ => pure ""

/-- `witness w`: close the goal by the witness `w`, checked by the kernel. -/
def witnessCore (wStx : Syntax) : TacticM Unit := do
  let g ← Refutation.Checker.enterRestrictions (← getMainGoal)
  replaceMainGoal [g]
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
    let report ← witnessReport goal sig w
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
