module

public import Lean

/-!
# Which parser wins a tactic keyword two packages define

The engine's `saturate` (`Tamalean.Engine.Tactics.RefutationInteractive`) shares its keyword with
Aesop's `saturate`, so a file importing both sees two parsers for it.  Ours is declared at high
priority, so it must win whatever the import order; `checkSaturate` fails if `saturate` parses
as Aesop's tactic (or as an ambiguous choice between the two).  `AesopFirst` and `EngineFirst`
run it under both orders.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.Priority

open Lean Elab Command

/-- Fail unless `saturate` parses as the engine's tactic.  This module imports neither package,
so that the files that run the check choose the import order; the tactic's kind is a plain name
literal. -/
meta def checkSaturate : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic "saturate" with
  | .error e => throwError "`saturate` does not parse: {e}"
  | .ok stx =>
    unless stx.getKind == `Tamalean.Core.Refutation.Interactive.saturateStx do
      throwError "`saturate` parses as `{stx.getKind}`, not as the engine's tactic"

end Tamalean.Test.Tactics.Priority
