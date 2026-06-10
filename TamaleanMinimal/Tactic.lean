import Lean
import TamaleanMinimal.BackwardSolver

open Lean
open Meta
open Elab.Tactic

def tamarinBackward : TacticM Unit :=
  do
    logInfo "Starting backward proof search..."
    logInfo "All goals:"
    let goals ← getUnsolvedGoals
    logInfo m!"{goals}"
    match goals with
    | [] => return
    | _ :: _ =>
      logInfo "First goal's target:"
      let target ← getMainTarget
      logInfo m!"{target}"

elab "tamarin_backward" : tactic =>
  tamarinBackward
