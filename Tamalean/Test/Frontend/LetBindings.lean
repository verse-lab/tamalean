module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `let` bindings, applied as Tamarin applies them

Tamarin reads a rule's `let` block as one substitution: the composition of its bindings, in which
the last binding applies first (`letBlock`, `lib/theory/src/Theory/Text/Parser/Let.hs:28–35`;
`compose`, `lib/term/src/Term/Substitution/SubstVFree.hs:189–192`).  So a binding's term sees only
the bindings before it.  Both front ends inlined the bindings recursively instead:
* in `rule Forward: let a = h(b) b = 'c' in …`, `b` in `a`'s term is a variable of the rule in
  Tamarin, and was `'c'` here, so `certify` proved `onlyc`, which Tamarin falsifies;
* `let x = h(x) in …` made the elaboration recurse without end.

`let_order.spthy`, through `tamarin-prover` 1.12.0: its rules are printed as
`[ In( h(b) ) ] --[ A( h(b) ) ]-> [ ]`, `[ In( h(x) ) ] --[ B( h(x) ) ]-> [ ]` and
`[ ] --[ C( h('a') ) ]-> [ ]`; its message derivation check warns that `b` and `x` are not
derivable from the premises; `onlyc` is falsified, and `notc`, `hashed` and `shadow` are
verified.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.LetBindings

open Tamalean.Metatheory Tamalean.Engine

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/let_order.spthy"

namespace LetOrder

/-- `let a = h(b) b = 'c' in [ In(a) ] --[ A(a) ]-> [ ]`: `b` in `a`'s term is a variable of the
rule. -/
example : ForwardRule =
    { name := "Forward", params := [⟨0⟩]
      premises := [.In (.func Fun.h [.metaVar ⟨0⟩])]
      actions := [.ProtoAction .A [.func Fun.h [.metaVar ⟨0⟩]]]
      conclusions := []
      sideConditions := [] } := rfl

/-- `let x = h(x) in [ In(x) ] --[ B(x) ]-> [ ]`: `x` in its own term is a variable of the rule. -/
example : SelfRule =
    { name := "Self", params := [⟨0⟩]
      premises := [.In (.func Fun.h [.metaVar ⟨0⟩])]
      actions := [.ProtoAction .B [.func Fun.h [.metaVar ⟨0⟩]]]
      conclusions := []
      sideConditions := [] } := rfl

/-- `let y = 'a' y = h(y) in [ ] --[ C(y) ]-> [ ]`: the second binding sees the first. -/
example : ShadowRule =
    { name := "Shadow", params := []
      premises := []
      actions := [.ProtoAction .C [.func Fun.h [.const "a"]]]
      conclusions := []
      sideConditions := [] } := rfl

theorem notc : Lemmas.notc := by certify

theorem hashed : Lemmas.hashed := by certify

theorem shadow : Lemmas.shadow := by certify

end LetOrder

/-! ## The embedded syntax -/

#guard_msgs in
tamarin_theory EmbeddedLet
builtins: hashing
rule Forward: let a = h(b) b = 'c' in [ In(a) ] --[ A(a) ]-> [ ]
rule Self: let x = h(x) in [ In(x) ] --[ B(x) ]-> [ ]
rule Shadow: let y = 'a' y = h(y) in [ ] --[ C(y) ]-> [ ]
end

namespace EmbeddedLet

example : ForwardRule =
    { name := "Forward", params := [⟨0⟩]
      premises := [.In (.func Fun.h [.metaVar ⟨0⟩])]
      actions := [.ProtoAction .A [.func Fun.h [.metaVar ⟨0⟩]]]
      conclusions := []
      sideConditions := [] } := rfl

example : SelfRule =
    { name := "Self", params := [⟨0⟩]
      premises := [.In (.func Fun.h [.metaVar ⟨0⟩])]
      actions := [.ProtoAction .B [.func Fun.h [.metaVar ⟨0⟩]]]
      conclusions := []
      sideConditions := [] } := rfl

example : ShadowRule =
    { name := "Shadow", params := []
      premises := []
      actions := [.ProtoAction .C [.func Fun.h [.const "a"]]]
      conclusions := []
      sideConditions := [] } := rfl

end EmbeddedLet

end Tamalean.Test.Frontend.LetBindings
