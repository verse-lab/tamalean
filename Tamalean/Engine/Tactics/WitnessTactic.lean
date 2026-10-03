import Tamalean.Engine.Tactics.RefutationTactic
import Tamalean.Engine.Normalized.Witness
import Tamalean.Engine.Search.RefutationGraph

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

`certify` proves all-traces lemmas; on a goal `witness` proves it says so (`witnessGoal?`).
-/

namespace Tamalean.Core.Witness

open Tamalean.Core TraceEval

variable {Sig : GProtocolSignature}

/-! ## Diagnosis (untrusted: it only words the error messages) -/

/-- A step, for a message: its position and its rule. -/
def stepLabel (registry : GRuleRegistry Sig) (k : Nat) (st : StepD Sig) : String :=
  match registry.rules[st.rule]? with
  | some r => s!"step {k} ({r.name})"
  | none => s!"step {k}"

/-- Why rule `r` cannot fire under `ρ` in `s`. -/
def whyNot (T : GTheory Sig) (s : StateD Sig) (r : GLawfulProtocolRule Sig)
    (ρ : Sig.TermValuation) : String :=
  let prem := premisesOf T r ρ
  match r.rule.sideConditions.find? (fun c => !condB T ρ c) with
  | some (.isFresh t) => s!"its parameter {T.normTerm (t.eval ρ)} is not a fresh name"
  | some (.isConst t) => s!"its parameter {T.normTerm (t.eval ρ)} is not a public name"
  | none =>
      match (persistentOf prem).find? (fun f => !s.persistent.contains f) with
      | some f => s!"its premise {f} is not in the state"
      | none =>
          let lin := linearOf prem
          match lin.find? (fun f => s.linear.count f < lin.count f) with
          | some f =>
              if s.linear.count f = 0 then s!"its premise {f} is not in the state"
              else s!"it consumes {f} {lin.count f} times, and the state has it \
                {s.linear.count f} times"
          | none => "it cannot fire"

/-- The first step of a witness that cannot fire, from `s`, with the reason. -/
def diagnoseReplay (registry : GRuleRegistry Sig) :
    StateD Sig → Nat → List (StepD Sig) → Option String
  | _, _, [] => none
  | s, k, st :: sts =>
      match registry.rules[st.rule]? with
      | none => some s!"step {k} names rule {st.rule}, and the registry has \
          {registry.rules.length} rules"
      | some r =>
          match fireD registry.theory s r st.valuation with
          | some s' => diagnoseReplay registry s' (k + 1) sts
          | none =>
              let arity := if st.vals.length < r.rule.params.length then
                  s!" ({r.name} has {r.rule.params.length} parameters, and the step gives \
                    {st.vals.length} values)"
                else ""
              some s!"{stepLabel registry k st} cannot fire: \
                {whyNot registry.theory s r st.valuation}{arity}"

/-- A fresh name the labels generate twice, with the two steps. -/
def diagnoseFresh (L : Labels Sig) : Option String :=
  let occ := freshOccs L
  occ.findSome? fun a => (occ.find? fun b => decide (a.1 = b.1) && decide (a.2 ≠ b.2)).map
    fun b => s!"the fresh name {a.1} is generated twice, at steps {a.2} and {b.2}"

/-- A formula, for a message. -/
def showF (φ : NNFFormula Sig) : String := Refutation.Graph.renderFormula φ

/-- Where the evaluator leaves `φ` undecided: the first quantifier it cannot decide. -/
partial def undecided (T : GTheory Sig) (L : Labels Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Option String
  | .and a b, tv, iv | .or a b, tv, iv =>
      if evalG T L a tv iv = none then undecided T L a tv iv else undecided T L b tv iv
  | φ@(.exM s x body), tv, iv =>
      match posGuards T x [] body with
      | none => some s!"the quantifier ∃?{x.val} of {showF φ} is not decided: ?{x.val} has no \
          guard, an action of its body in which it occurs where normalization keeps it (not \
          under a theory symbol), or an equation with a fixed side"
      | some gs => (cands T L tv gs).findSome? fun c =>
          let tv' := tv.set x (T.normTerm c)
          if s.okB (T.normTerm c) && evalG T L body tv' iv = none then
            undecided T L body tv' iv else none
  | φ@(.allM s x body), tv, iv =>
      match negGuards T x [] body with
      | none => some s!"the quantifier ∀?{x.val} of {showF φ} is not decided: ?{x.val} has no \
          guard, an action of its premise in which it occurs where normalization keeps it (not \
          under a theory symbol), or an equation with a fixed side"
      | some gs => (cands T L tv gs).findSome? fun c =>
          let tv' := tv.set x (T.normTerm c)
          if s.okB (T.normTerm c) && evalG T L body tv' iv = none then
            undecided T L body tv' iv else none
  | φ@(.exT i body), tv, iv =>
      if inTraceIfTrue i body then
        (List.range L.length).findSome? fun k =>
          if evalG T L body tv (iv.set i k) = none then undecided T L body tv (iv.set i k)
          else none
      else some s!"the quantifier ∃#{i.val} of {showF φ} is not decided: its body has no \
        action at #{i.val} that bounds it to the trace"
  | φ@(.allT i body), tv, iv =>
      if trueBeyond i body then
        (List.range L.length).findSome? fun k =>
          if evalG T L body tv (iv.set i k) = none then undecided T L body tv (iv.set i k)
          else none
      else some s!"the quantifier ∀#{i.val} of {showF φ} is not decided: its premise has no \
        action at #{i.val} that bounds it to the trace"
  | _, _, _ => none

/-- Why `φ`, which the evaluator finds false, is false: the subformula that fails, with the
values of the quantifiers above it. -/
partial def whyFalse (T : GTheory Sig) (L : Labels Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → String
  | .ff, _, _ => "⊥ is false"
  | .atom pos (.action A i), tv, iv =>
      if pos then s!"{A.evalT T tv} does not occur at step {iv i} (#{i.val})"
      else s!"{A.evalT T tv} occurs at step {iv i} (#{i.val})"
  | .atom pos (.mEq a b), tv, _ =>
      if pos then s!"{T.normTerm (a.eval tv)} ≠ {T.normTerm (b.eval tv)}"
      else s!"{T.normTerm (a.eval tv)} = {T.normTerm (b.eval tv)}"
  | .atom pos (.tLt i j), _, iv =>
      s!"#{i.val} = {iv i} is {if pos then "not " else ""}before #{j.val} = {iv j}"
  | .atom pos (.tEq i j), _, iv =>
      s!"#{i.val} = {iv i} and #{j.val} = {iv j} are {if pos then "not " else ""}equal"
  | .and a b, tv, iv =>
      if evalG T L a tv iv = some false then whyFalse T L a tv iv else whyFalse T L b tv iv
  | φ@(.or a b), tv, iv =>
      s!"neither side of {showF φ} holds: {whyFalse T L a tv iv}; and {whyFalse T L b tv iv}"
  | φ@(.exM _ x body), tv, _ =>
      let cs := match posGuards T x [] body with
        | some gs => (cands T L tv gs).map T.normTerm
        | none => []
      s!"no value of ?{x.val} satisfies {showF φ} (its candidates: {cs.take 6}\
        {if cs.length > 6 then ", …" else ""})"
  | φ@(.allM s x body), tv, iv =>
      let cs := match negGuards T x [] body with
        | some gs => (cands T L tv gs).map T.normTerm
        | none => []
      match cs.find? (fun c => s.okB c && evalG T L body (tv.set x c) iv = some false) with
      | some c => s!"at ?{x.val} = {c}: {whyFalse T L body (tv.set x c) iv}"
      | none => s!"{showF φ} is false"
  | φ@(.exT _ _), _, _ => s!"no step satisfies {showF φ}"
  | φ@(.allT i body), tv, iv =>
      match (List.range L.length).find? (fun k => evalG T L body tv (iv.set i k) = some false) with
      | some k => s!"at #{i.val} = {k}: {whyFalse T L body tv (iv.set i k)}"
      | none => s!"{showF φ} is false"
  | φ, _, _ => s!"{showF φ} is false"

/-- **Why a witness fails the check**, or `""` when it passes: the first step that cannot fire, a
fresh name generated twice, or why the evaluator does not find the formula true on the labels. -/
def diagnose (registry : GRuleRegistry Sig) (φ : TraceFormula Sig) (w : List (StepD Sig)) :
    String :=
  match diagnoseReplay registry ⟨[], []⟩ 0 w with
  | some msg => msg
  | none =>
      let L := labelsD registry w
      match diagnoseFresh L with
      | some msg => msg
      | none =>
          let ψ := φ.toNNF true
          let tv := TraceFormula.dummyTV Sig
          let iv := TraceFormula.dummyIV
          match evalG registry.theory L ψ tv iv with
          | some true => ""
          | some false => s!"the trace does not satisfy the formula: \
              {whyFalse registry.theory L ψ tv iv}"
          | none => s!"the formula is outside the fragment the evaluator decides: \
              {(undecided registry.theory L ψ tv iv).getD (showF ψ)}"

end Tamalean.Core.Witness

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
    -- `check registry φ w = true`, by `rfl`: the kernel evaluates the check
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
