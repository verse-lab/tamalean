import Lean

/-!
# Which parser wins a tactic keyword two packages define

`TamaleanCore` defines tactics whose keywords Mathlib, Batteries or Aesop also use: its own
`saturate` (Aesop has one) and its copies of `set`, `split_ifs` (Mathlib) and `by_contra`
(Batteries).  A file importing both sees two parsers for each keyword.  `TamaleanCore`'s are
declared at high priority, so they must win whatever the import order;
`checkTamaleanTactics` fails if any of these parses as another package's tactic (or as an
ambiguous choice between two).  `AesopFirst` and `CoreFirst` run it under both orders.
-/

namespace TamaleanMinimalExample.TacticPriority

open Lean Elab Command

/-- One use of each keyword whose parser `TamaleanCore` shares with another package. -/
def sharedKeywords : List String :=
  ["saturate", "set x := 1 with h", "split_ifs with h", "by_contra h"]

/-- Fail unless every shared keyword parses as `TamaleanCore`'s tactic. -/
def checkTamaleanTactics : CommandElabM Unit := do
  for src in sharedKeywords do
    match Parser.runParserCategory (← getEnv) `tactic src with
    | .error e => throwError "`{src}` does not parse: {e}"
    | .ok stx =>
      unless stx.getKind.getRoot == `TamaleanCore do
        throwError "`{src}` parses as `{stx.getKind}`, not as TamaleanCore's tactic"

end TamaleanMinimalExample.TacticPriority
