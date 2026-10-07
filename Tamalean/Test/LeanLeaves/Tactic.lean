import Tamalean.Test.LeanLeaves.Census
import Tamalean.Test.LeanLeaves.Prototype
import Tamalean.Test.LeanLeaves.Fast
import Tamalean.Test.LeanLeaves.Lemmas
import Tamalean.Engine.Tactics.RefutationInteractive
import Batteries.Tactic.OpenPrivate

/-!
# Experiment: `certify` with a census, and with leaves closed in Lean's context

Nothing here changes `certify`.  The module adds elaborators for the syntax of `certify`,
`certify_leaf` and `certify_all_traces` that step in only when an option of the experiment is
set, and otherwise decline (`throwUnsupportedSyntax`), which hands the syntax to the original
elaborators.  A file that does not import this module, or sets none of the options, runs the
tactics as they are.

* `set_option tamalean.census true`: before the tactic proves its goal, as it always does, it
  logs the census of the plan the search finds (`censusData`).
* `set_option tamalean.leanLeaves "<mode>"`: the tactic proves its goal with the prototype
  (`leanLeavesCurrentLeaf`): the same search, the spine checked by the kernel, and the leaves the
  mode leaves open closed in Lean's context.

`certify_lean_leaves "<mode>"` is the prototype under its own name.
-/

/-- The census of the experiment on Lean-context leaves: `certify`, `certify_leaf` and
`certify_all_traces` log, for the plan they find, every node and what closes every leaf. -/
register_option tamalean.census : Bool := {
  defValue := false
  descr := "experiment: log the census of the plan `certify` finds (measurements only)"
}

namespace Tamalean.Test.LeanLeaves

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Interactive

open private certifyCurrentLeafCore from Tamalean.Engine.Tactics.RefutationInteractive

private unsafe def evalStringImpl (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

/-- Evaluate a closed `String` term with the engine's compiled code. -/
@[implemented_by evalStringImpl]
def evalString (_e : Expr) : MetaM String := return ""

def rawOf (s? : Option (TSyntax `term)) : Option Syntax := s?.map (·.raw)

def fuelOf (fuel? : Option (TSyntax `num)) : Nat := (fuel?.map (·.getNat)).getD 26

/-- The criteria data the search runs with at the current leaf. -/
def leafCriteria (registry : Expr) (overEveryTrace : Bool) : MetaM Expr := do
  if overEveryTrace then
    criteriaData (← mkAppOptM `Tamalean.Core.RedundancyCriteria.none #[none, some registry])
  else searchCriteria

/-- Log the census of the plan the search finds from the current leaf. -/
def censusCurrentLeaf (tacticName : String) (refsStx? : Option Syntax) (fuel : Nat)
    (overEveryTrace : Bool := false) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    let refsExpr ← elabRefs registry refsStx?
    let D ← leafCriteria registry overEveryTrace
    let s ← evalString (← mkAppM ``censusData #[registry, refsExpr, D, mkNatLit fuel, ctx])
    let decl := (← Term.getDeclName?).getD .anonymous
    logInfo m!"CENSUS-BEGIN tactic={tacticName} decl={decl}\n{s}"

/-- The goal is one `certify` proves by a trace, not by a plan. -/
def provedByTrace (t : Expr) : TacticM Bool := do
  return (← Witness.Tactic.witnessGoal? t).isSome || (← Witness.Tactic.nonRedundantGoal? t).isSome

/-- The preludes and closers of the experiment: `check_open`'s (`Tools.basic`), the fast prelude
(`realizeFast`; `fastTime` and `fastNoFacts` realize only the constraints a closer reads), and
`grind` restricted to the translation lemmas (`tamaleaf`). -/
def tools : Tools := Tools.basic.orElse {
  prelude
    | "fast" => some (realizeFast .all)
    | "fastTime" => some (realizeFast .time)
    | "fastNoFacts" => some (realizeFast .noFacts)
    | "fastFacts" => some (realizeFast .all { traceFacts := true })
    | "fastInst" => some (realizeFast .all { traceFacts := true, instances := true })
    | "fastTheory" => some (realizeFast .all { traceFacts := true, theoryFacts := true })
    | "fastAll" => some (realizeFast .all { traceFacts := true, instances := true, theoryFacts := true })
    | _ => none
  closer
    | "grindR" => some do
        evalTactic (← `(tactic| grind -abstractProof only [$(mkIdent `tamaleaf):ident]))
    | "grindRsmall" => some do
        evalTactic (← `(tactic| grind -abstractProof (splits := 2) (ematch := 2) (gen := 4)
          (instances := 200) only [$(mkIdent `tamaleaf):ident]))
    | "grindRall" => some do
        evalTactic (← `(tactic| grind -abstractProof [$(mkIdent `tamaleaf):ident]))
    | _ => none }

/-- The experiment is on: an option asks for the census or for Lean-context leaves. -/
def experimentOn : CoreM Bool := do
  let o ← getOptions
  return tamalean.census.get o || tamalean.leanLeaves.get o != ""

/-- The back half of the three tactics under the experiment's options: the census, if asked for,
then the proof, by the prototype if a mode is set and by `certify`'s own back half otherwise. -/
def experimentCurrentLeaf (tacticName : String) (refsStx? : Option Syntax) (fuel : Nat)
    (overEveryTrace : Bool := false) (mode? : Option String := none) : TacticM Unit := do
  if tamalean.census.get (← getOptions) then
    censusCurrentLeaf tacticName refsStx? fuel overEveryTrace
  let cfg ← Cfg.read mode?
  if cfg.mode != "" then
    leanLeavesCurrentLeaf tools tacticName cfg refsStx? fuel overEveryTrace
  else
    certifyCurrentLeafCore tacticName "" refsStx? fuel (overEveryTrace := overEveryTrace)

/-- `certify`'s front half (enter over non-redundant traces, seed the lemmas), then the
experiment's back half.  Declines a goal `certify` proves by a trace. -/
def certifyExperiment (refs ls : Option Syntax) (fuel : Nat) (mode? : Option String := none) :
    TacticM Unit := do
  if ← provedByTrace (← (← getMainGoal).getType) then throwUnsupportedSyntax
  refuteEnterCore refs "certify"
  if (← getGoals).isEmpty then
    logInfo m!"CENSUS-BEGIN tactic=certify decl={(← Term.getDeclName?).getD .anonymous}\n\
      CENSUS seed-closed\nCENSUS-END"
    return
  seedWithClause ls
  experimentCurrentLeaf "certify" refs fuel (mode? := mode?)

/-- `certify_lean_leaves ["mode"] [fuel] [using refs] [with lemmas]`: the prototype.  `certify`
with the leaves the mode leaves open (default `noLeaf`: every explicit leaf) closed in Lean's
context, by the prelude and the closers the options `tamalean.leanLeaves.prelude` and
`tamalean.leanLeaves.closers` name. -/
syntax (name := certifyLeanLeavesStx)
  "certify_lean_leaves" (ppSpace str)? (ppSpace num)? (" using " term)? (" with " term)? : tactic

elab_rules : tactic
  | `(tactic| certify_lean_leaves $[$mode]? $[$fuel]? $[using $refs]? $[with $ls]?) =>
      certifyExperiment (rawOf refs) (rawOf ls) (fuelOf fuel)
        (mode? := some ((mode.map (·.getString)).getD "noLeaf"))
  | `(tactic| certify $[$fuel]? $[using $refs]? $[with $ls]?) => do
      unless ← experimentOn do throwUnsupportedSyntax
      certifyExperiment (rawOf refs) (rawOf ls) (fuelOf fuel)
  | `(tactic| certify_leaf $[$fuel]? $[using $refs]? $[with $ls]?) => do
      unless ← experimentOn do throwUnsupportedSyntax
      seedWithClause (rawOf ls)
      experimentCurrentLeaf "certify_leaf" (rawOf refs) (fuelOf fuel)
  | `(tactic| certify_all_traces $[$fuel]? $[using $refs]? $[with $ls]?) => do
      unless ← experimentOn do throwUnsupportedSyntax
      let t ← (← getMainGoal).getType
      if ← provedByTrace t then throwUnsupportedSyntax
      match ← readStatement t with
      | .holds (some _) _ | .holdsNormalized .. => pure ()
      | _ => throwUnsupportedSyntax
      enterSeedOverEveryTrace
      seedWithClause (rawOf ls)
      experimentCurrentLeaf "certify_all_traces" (rawOf refs) (fuelOf fuel) (overEveryTrace := true)

end Tamalean.Test.LeanLeaves
