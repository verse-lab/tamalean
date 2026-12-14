module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Indexed variables, read as Tamarin reads them

Tamarin reads `x.N` as the variable `x` with index `N`, and the index is `0` by default, so `x.0`
is `x` and `x.1` is another variable (`indexedIdentifier`,
`lib/theory/src/Theory/Text/Parser/Token.hs:403–406`).  Its identifier, `.` and number are
lexemes, so white space may stand around the `.`, and the number is read in decimal (`x . 01` is
`x.1`).  The `.spthy` reader read `x.0` as a variable other than `x`: `~k.0` was a second,
unconstrained fresh variable, and `certify` proved the exists-trace lemma `distinct` below, which
Tamarin falsifies.

`indexed_vars.spthy`, through `tamarin-prover` 1.12.0: all wellformedness checks succeed, `same`,
`two_apart` and `two_same` are verified, and `distinct` is falsified.

The embedded `tamarin_theory` cannot read `x.1` as Tamarin does, since Lean reads it as `x`
followed by `.1`: it rejects an indexed variable with an error.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Test.Frontend.IndexedVariables

open Tamalean.Core

tamarin_theory_file "../Spthy/spthy/indexed_vars.spthy"

namespace IndexedVars

/-- `rule Gen: [ Fr(~k) ] --[ Pair(~k, ~k.0) ]-> [ ]`: one fresh variable, logged twice. -/
example : GenRule =
    { name := "Gen", params := [⟨0⟩]
      premises := [.Fr (.metaVar ⟨0⟩)]
      actions := [.ProtoAction .Pair [.metaVar ⟨0⟩, .metaVar ⟨0⟩]]
      conclusions := []
      sideConditions := [.isFresh (.metaVar ⟨0⟩)] } := rfl

/-- `rule Two: [ In(x), In(x.1) ] --[ Three(x, x.1, x . 01) ]-> [ ]`: `x.1` is a variable other
than `x`, and `x . 01` is `x.1`. -/
example : TwoRule =
    { name := "Two", params := [⟨0⟩, ⟨1⟩]
      premises := [.In (.metaVar ⟨0⟩), .In (.metaVar ⟨1⟩)]
      actions := [.ProtoAction .Three [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨1⟩]]
      conclusions := []
      sideConditions := [] } := rfl

/-- `lemma same: "All a b #i.0. Pair(a, b) @ i ==> a = b.0"`: the binder `#i.0` is `#i`, and `b.0`
is `b`. -/
example : Lemmas.same =
    ModuloTheory.Holds registry.textbook
      (.allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
        (.action (.ProtoAction .Pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩)
        (.mEq (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)))))) := rfl

theorem same : Lemmas.same := by certify

theorem two_same : Lemmas.two_same := by certify

theorem two_apart : Lemmas.two_apart := by certify

end IndexedVars

-- The embedded syntax rejects an indexed variable.
/--
error: tamarin_theory: `~k.0`: indexed variables are not supported in `tamarin_theory` (Tamarin reads `x.N` as the variable `x` with index `N`, and `x.0` as `x`; `tamarin_theory_file` reads them so); name the variable without an index
-/
#guard_msgs in
tamarin_theory EmbeddedIndexed
rule Gen: [ Fr(~k) ] --[ Pair(~k, ~k.0) ]-> [ ]
end

end Tamalean.Test.Frontend.IndexedVariables
