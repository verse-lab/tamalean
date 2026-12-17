module

public import Tamalean.Engine.Tactics.RefutationTactic
public import Tamalean.Engine.Tactics.ModelBridge
public import Tamalean.Engine.Search.WitnessDiagnosis
public meta import Tamalean.Engine.Tactics.RefutationTactic
public meta import Tamalean.Engine.Tactics.ModelBridge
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

The registry is any registry.  For a lemma the frontend states (a `model.Holds φ`, a lemma the
`.spthy` reader read) it is the model's textbook registry, `registry.textbook`.  There the trace is
one of the textbook attacker, or else one of the registry's split attacker (a witness written
against the registry, `Witness.ofNamed registry …`), which the bridge one way takes to the textbook
attacker (`textbookLift?`: for a model with the bridge's requirements and a formula without `KU`,
with its time points guarded, and closed).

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

open Tamalean.Spec

namespace Tamalean.Engine.Witness.Tactic

open Lean Meta Elab Tactic Tamalean.Engine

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
  unless rules.isAppOfArity ``GRuleRegistry.rules 3 do return none
  let registry := rules.getAppArgs[2]!
  let some inst ← synthInstance? (← mkAppM ``ModuloTheory #[registry]) | return none
  let eqs ← mkAppOptM ``ModuloTheory.equations #[none, none, some registry, some inst]
  unless ← isDefEq E eqs do return none
  return some (registry, inst)

private def satHeads : List Name :=
  [`Tamalean.Engine.ModuloTheory.Sat, `Tamalean.Spec.TraceFormula.SatE,
    `Tamalean.Spec.TraceFormula.Sat]

private def holdsHeads : List Name :=
  [`Tamalean.Engine.ModuloTheory.Holds, `Tamalean.Spec.TraceFormula.HoldsE,
    `Tamalean.Spec.TraceFormula.Holds]

/-- Read an exists-trace statement, or an all-traces one, at the head of `e`. -/
private def readLemma? (heads : List Name) (e : Expr) : MetaM (Option (Expr × Option Expr × Expr)) := do
  let e ← exposeAt heads e
  let args := e.getAppArgs
  -- the registry's statements take the signature's destructors (`Destructors`) after it; the
  -- statement modulo equations (`heads[1]`, the specification's) takes none
  if e.isAppOfArity heads[0]! 5 then
    return some (args[2]!, some args[3]!, args[4]!)
  if e.isAppOfArity heads[1]! 4 then
    return (← registryOfRules? args[1]! args[2]!).map fun (r, i) => (r, some i, args[3]!)
  if e.isAppOfArity heads[2]! 5 then
    return some (args[2]!, none, args[4]!)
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
  [`Tamalean.Engine.ModuloTheory.SatNonRedundant, `Tamalean.Spec.TraceFormula.SatNonRedundant]

private def holdsNonRedundantHeads : List Name :=
  [`Tamalean.Engine.ModuloTheory.HoldsNonRedundant,
    `Tamalean.Spec.TraceFormula.HoldsNonRedundant]

/-- Read a statement over non-redundant traces at the head of `e`: over the model's criteria
(`heads[0]`), or over explicit ones (`heads[1]`).  Returns the registry, the criteria and the
formula. -/
private def readNonRedundant? (heads : List Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let e ← exposeAt heads e
  let args := e.getAppArgs
  if e.isAppOfArity heads[0]! 8 then
    let R ← mkAppOptM `Tamalean.Metatheory.HasRedundancyCriteria.criteria
      #[none, none, some args[2]!, some args[3]!, some args[6]!]
    return some (args[2]!, R, args[7]!)
  if e.isAppOfArity heads[1]! 6 then
    return some (args[2]!, args[4]!, args[5]!)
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
criteria on a model without theory symbols (`Builtin.criteria` with the theory
that has none, `DeductionOrder.Requirements.ofEmpty`) and the checker's evidence for them is the
built-in one: `Builtin.nonRedundant_of_nonRedundantB`, whose premise
`Witness.nonRedundantB registry D w = true`, for the data `D` the search runs with, is
`Eq.refl true`, which the kernel evaluates.  The theorem's other premises say that the theory has
no symbols and that `D` is the data of those criteria; they hold by `rfl`, and are checked here,
before any search.  These are the criteria `Witness.nonRedundantB` decides entirely.

For other criteria this is why there is none: a model over Diffie-Hellman or xor, whose
criteria include normal construction and normal deduction at the theory's symbols
(`Builtin.deductionCriteria`, `Builtin.deductionOrderCriteria` and
`Builtin.criteria`), a model over multiset union, whose criteria include union
elements (`Builtin.unionCriteria`: `Witness.nonRedundantB` does not decide that criterion), and
criteria of a model's own. -/
def builtinKeeps? (sig registry R : Expr) : MetaM (Except String (Expr → Expr)) := do
  -- the model's criteria are its instance's: unfold instances, and not the criteria's definitions
  let R' ← whnfI R
  if R'.isAppOf `Tamalean.Metatheory.Builtin.unionCriteria then
    return .error "these criteria include union elements (a model over multiset union), which \
      that check does not decide"
  -- the criteria with normal deduction on a model without theory symbols: the check decides
  -- them, where the theory's symbols and its declared symbols are none
  if R'.isAppOfArity `Tamalean.Metatheory.Builtin.criteria 7 then
    let args := R'.getAppArgs
    let D ← Refutation.Checker.criteriaData R
    let thm := mkAppN
      (mkConst `Tamalean.Metatheory.Builtin.nonRedundant_of_nonRedundantB)
      #[sig, args[1]!, registry, args[3]!, args[4]!, args[5]!, args[6]!, D]
    if let .forallE _ _ premises _ ← inferType thm then
      if let some side ← rflPremises 7 premises then
        let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
        return .ok fun w => mkAppN (mkApp thm w) (side.push hchk)
    -- the data are the criteria's own, so a premise fails because the theory has symbols
    return .error "these criteria include normal construction and normal deduction at the \
      symbols of a theory (a model over Diffie-Hellman or xor), which that check does not decide"
  if R'.isAppOf `Tamalean.Metatheory.Builtin.deductionCriteria ||
      R'.isAppOf `Tamalean.Metatheory.Builtin.deductionOrderCriteria then
    return .error "these criteria include normal construction (a model over Diffie-Hellman or \
      xor)"
  return .error "these criteria are not the built-in ones"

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
          built-in criteria on a model without theory symbols alone \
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
  let C ← Refutation.Checker.carrierE goal.registry
  let D ← Refutation.Checker.destructorsE goal.registry
  let pf := if goal.attack then
      mkAppN (mkConst `Tamalean.Metatheory.Witness.not_holdsNonRedundant_of_check)
        #[sig, D, goal.registry, C, R, goal.formula.appArg!, w, hchk, keeps]
    else
      mkAppN (mkConst `Tamalean.Metatheory.Witness.satNonRedundant_of_check)
        #[sig, D, goal.registry, C, R, goal.formula, w, hchk, keeps]
  g.assign pf

/-- **Close the goal `g` over non-redundant traces, which `goal` reads, by the witness `w`,
through the bridge**: `Witness.satNonRedundant_of_check_of_bridgeable`, or
`Witness.not_holdsNonRedundant_of_check_of_bridgeable`, applied to the witness check, which is
`Eq.refl true` as in `closeWithWitness`, and to `hb`, the proof that the formula is bridgeable
(`keptBy`).  The kernel evaluates both; nothing is asked of the criteria `R` on the trace. -/
def closeWithBridgedWitness (g : MVarId) (goal : WitnessGoal) (sig R w hb : Expr) :
    MetaM Unit := do
  let hchk := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  let C ← Refutation.Checker.carrierE goal.registry
  let D ← Refutation.Checker.destructorsE goal.registry
  let pf := if goal.attack then
      mkAppN (mkConst `Tamalean.Metatheory.Witness.not_holdsNonRedundant_of_check_of_bridgeable)
        #[sig, D, goal.registry, C, R, goal.formula.appArg!, w, hchk, hb]
    else
      mkAppN (mkConst `Tamalean.Metatheory.Witness.satNonRedundant_of_check_of_bridgeable)
        #[sig, D, goal.registry, C, R, goal.formula, w, hchk, hb]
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
  let C ← Refutation.Checker.carrierE goal.registry
  let D ← Refutation.Checker.destructorsE goal.registry
  let pf ← match goal.inst? with
    | some inst =>
      -- the normalizer's faithfulness to the equations, which instance search finds
      let F ← synthInstance
        (← Refutation.Checker.mkAppMI `Tamalean.Engine.LawfulCarrier #[goal.registry])
      pure <| if goal.attack then
          mkAppN (mkConst `Tamalean.Engine.ModuloTheory.not_holds_of_witness)
            #[sig, D, goal.registry, C, inst, F, goal.formula.appArg!, w, hchk]
        else
          mkAppN (mkConst `Tamalean.Engine.ModuloTheory.sat_of_witness)
            #[sig, D, goal.registry, C, inst, F, goal.formula, w, hchk]
    | none =>
      pure <| if goal.attack then
          mkAppN (mkConst `Tamalean.Metatheory.Witness.not_holds_of_check)
            #[sig, D, goal.registry, C, goal.formula.appArg!, w, hchk]
        else
          mkAppN (mkConst `Tamalean.Metatheory.Witness.sat_of_check)
            #[sig, D, goal.registry, C, goal.formula, w, hchk]
  g.assign pf

/-- **Why the trace `w` is no witness of `goal`**, or no attack on it: the witness check,
compiled, says which step cannot fire or which part of the formula fails (`diagnose`); empty where
the check passes.  For error messages only: the kernel decides the check. -/
def witnessReport (goal : WitnessGoal) (sig w : Expr) : MetaM String :=
  try
    let C ← Refutation.Checker.carrierE goal.registry
    let D ← Refutation.Checker.destructorsE goal.registry
    evalString (mkAppN (mkConst ``diagnose) #[sig, D, goal.registry, C, goal.formula, w])
  catch _ => pure ""

/-- Why a goal against the textbook attacker is not taken to the registry's split attacker by the
one-way bridge: the model has no requirements for it, or the formula is not bridgeable. -/
inductive TextbookLiftObstacle where
  | requirements (why : String)
  | formula (why : String)

/-- A goal against the textbook attacker taken to the registry's split attacker: the goal there,
its statement, and the proof of the first from a proof of the second. -/
abbrev TextbookLift := WitnessGoal × Expr × (Expr → MetaM Expr)

/-- **The one-way bridge for a goal against the textbook attacker**: for a goal over
`registry.textbook`, the same goal over `registry` (its statement and the goal that reads it) and
the proof of the first from a proof of the second (`TextbookAttacker.sat_of_moduloSat`,
`TextbookAttacker.not_holds_of_not_moduloHolds`, and over normalized traces `satNormalized_of_sat`,
`not_holdsNormalized_of_not_holds`).  The bridge asks the model's requirements
(`TextbookRequirements`) and a bridgeable formula (no `KU`, time points guarded, closed); without
them, why not.  `none` for any other goal. -/
def textbookLift? (goal : WitnessGoal) :
    MetaM (Option (Except TextbookLiftObstacle TextbookLift)) := do
  let some base ← Refutation.Checker.textbookRegistryBase? goal.registry | return none
  let φ := if goal.attack then goal.formula.appArg! else goal.formula
  if (← Refutation.Checker.textbookRequirements? base).isNone then
    return some (.error (.requirements (← Refutation.Checker.missingTextbookRequirements base)))
  let hb ← match ← Refutation.Checker.bridgeableProof? φ with
    | .ok hb => pure hb
    | .error why => return some (.error (.formula why))
  let inst? ← goal.inst?.mapM fun _ => do
    synthInstance (← mkAppM `Tamalean.Engine.ModuloTheory #[base])
  let (stmt, lift) ← match inst?.isSome, goal.attack with
    | true, false => pure (← mkAppM `Tamalean.Engine.ModuloTheory.Sat #[base, φ],
        `Tamalean.Metatheory.TextbookAttacker.sat_of_moduloSat)
    | true, true => pure (mkNot (← mkAppM `Tamalean.Engine.ModuloTheory.Holds #[base, φ]),
        `Tamalean.Metatheory.TextbookAttacker.not_holds_of_not_moduloHolds)
    | false, false => pure (← mkAppM `Tamalean.Spec.TraceFormula.Sat #[base, φ],
        `Tamalean.Metatheory.TextbookAttacker.satNormalized_of_sat)
    | false, true => pure (mkNot (← mkAppM `Tamalean.Spec.TraceFormula.Holds #[base, φ]),
        `Tamalean.Metatheory.TextbookAttacker.not_holdsNormalized_of_not_holds)
  return some (.ok ({ goal with registry := base, inst? }, stmt, fun m => mkAppM lift #[hb, m]))

/-- **Close the goal `g` against the textbook attacker by the one-way bridge**, applied to a new
goal, the statement `stmt` over the registry, which it returns. -/
def assignTextbookLift (tactic : String) (g : MVarId) (stmt : Expr) (lift : Expr → MetaM Expr) :
    MetaM MVarId := do
  let m ← mkFreshExprSyntheticOpaqueMVar stmt (← g.getTag)
  let pf ← lift m
  unless ← isDefEq (← g.getType) (← inferType pf) do
    throwError "{tactic}: the goal against the textbook attacker is not the statement the \
      bridge proves{indentExpr (← inferType pf)}"
  g.assign pf
  return m.mvarId!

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
    let noun := if goal.attack then "the trace is no attack" else "the trace is no witness"
    if report.isEmpty then
      closeWithWitness g goal sig w
      replaceMainGoal []
      return
    -- against the textbook attacker, a trace of the registry's split attacker, through the
    -- one-way bridge
    match ← textbookLift? goal with
    | none => throwError "witness: {noun}: {report}"
    | some (.error o) =>
        let why := match o with
          | .requirements why | .formula why => why
        throwError "witness: {noun} of the textbook attacker: {report}\nA trace of the \
          registry's split attacker is taken to the textbook attacker only for a model with the \
          requirements of the bridge and a formula without `KU`, with its time points guarded, \
          and closed: {why}"
    | some (.ok (lifted, stmt, lift)) =>
        let report' ← witnessReport lifted sig w
        unless report'.isEmpty do
          throwError "witness: {noun}: {report'}\nRead as a trace of the textbook attacker \
            instead of one of the registry's split attacker, it is none either: {report}"
        let m ← assignTextbookLift "witness" g stmt lift
        closeWithWitness m lifted sig w
        replaceMainGoal []

/-- `witness w` — prove an exists-trace lemma (`Sat`) by a trace that satisfies it, or refute an
all-traces lemma (`¬ Holds`) by a trace that violates it.  `w : List (Witness.StepD Sig)` lists
the trace's steps, each a rule and the values of its parameters (`Witness.ofNamed registry
[("fr", [~0]), …]` names the rules).  The kernel checks the replay, the fresh names and the
formula, by evaluation. -/
syntax (name := witnessStx) "witness " term : tactic

@[tactic witnessStx] def evalWitness : Tactic := fun stx => do
  match stx with
  | `(tactic| witness $w) => do
      Tamalean.Engine.Tactics.ModelBridge.bridgeGoal "witness"
      witnessCore w
  | _ => throwUnsupportedSyntax

end Tamalean.Engine.Witness.Tactic
