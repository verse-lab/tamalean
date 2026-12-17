module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Public names, lexed as Tamarin lexes them

Tamarin reads `'…'` with its quote as a lexeme, so the white space (and comments) after the
opening quote are skipped, while those before the closing quote are part of the name; and a name
has at least one character (`singleQuoted`, `singleQuotedString`,
`lib/theory/src/Theory/Text/Parser/Token.hs:303–304, 459–460`).  Both front ends kept the blanks
after the opening quote, so `' a'` and `'a'` were two names, and read `''` as the empty name.

`quoted_blanks.spthy`, through `tamarin-prover` 1.12.0: all wellformedness checks succeed, and
`lead` and `trail` are verified.  On `err_quote_empty.spthy` it stops with a parse error
(`unexpected "'"`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.QuotedNames

open Tamalean.Metatheory Tamalean.Engine

tamarin_theory_file "../Spthy/spthy/quoted_blanks.spthy"

namespace QuotedBlanks

/-- `Lead(' a', 'a')`: one name. -/
example : LeadRule =
    { name := "Lead", params := []
      premises := []
      actions := [.ProtoAction .Lead [.const "a", .const "a"]]
      conclusions := []
      sideConditions := [] } := rfl

/-- `Trail('a ', 'a')`: two names. -/
example : TrailRule =
    { name := "Trail", params := []
      premises := []
      actions := [.ProtoAction .Trail [.const "a ", .const "a"]]
      conclusions := []
      sideConditions := [] } := rfl

theorem lead : Lemmas.lead := by certify

theorem trail : Lemmas.trail := by certify

end QuotedBlanks

/--
error: ../Spthy/spthy/err_quote_empty.spthy:3:19: tamarin_theory_file: an empty public name `''`: Tamarin's names have at least one character
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_quote_empty.spthy"

/-! ## The embedded syntax -/

tamarin_theory EmbeddedQuoted
rule Lead: [ ] --[ Lead(' a', 'a') ]-> [ ]
end

example : EmbeddedQuoted.LeadRule =
    { name := "Lead", params := []
      premises := []
      actions := [.ProtoAction .Lead [.const "a", .const "a"]]
      conclusions := []
      sideConditions := [] } := rfl

/--
error: tamarin_theory: an empty public name `''`: Tamarin's names have at least one character
-/
#guard_msgs in
tamarin_theory EmbeddedEmpty
rule R: [ ] --[ A('') ]-> [ ]
end

end Tamalean.Test.Frontend.QuotedNames
