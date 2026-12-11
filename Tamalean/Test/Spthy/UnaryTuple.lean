module

public import Tamalean.Core
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# A symbol of arity one applied to several arguments

Tamarin parses the argument of a function symbol of arity one as a tuple (`naryOpApp`,
`lib/theory/src/Theory/Text/Parser/Term.hs:94–95`), so `h(a, b)` is `h(<a, b>)`.  The reader
stopped at such an application ("`h` is declared with arity 1 but applied to 2 argument(s)"),
which stops Alethea models of Tamarin's distribution; it now reads it as Tamarin does
(`Tamalean.Core.Frontend.appArgs`).

`spthy/unary_tuple.spthy`, which `tamarin-prover` 1.12.0 verifies with no wellformedness
warning, writes `h(…)` with two and three arguments in a rule, with two in an equation, and
`h(<a, <b, 'tag'>>)` in a lemma.  The lemma `hashed_tuple` holds because the rule's
`h(~a, ~b, 'tag')` is the lemma's `h(<a, <b, 'tag'>>)`.  The witness of `second_known` opens the
output `h(~a, ~b)` with the equation, which holds because `second(h(x, y)) = y` is
`second(h(<x, y>)) = y`.
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/unary_tuple.spthy"

namespace UnaryTuple

open Tamalean.Core

/-- The rule's applications of `h` are applications to tuples. -/
example : SendRule.conclusions = [.Out (.func .h [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]])] :=
  rfl

example : SendRule.actions =
    [.ProtoAction .Sent [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
     .ProtoAction .Hashed [.func .h [.func .pair [.metaVar ⟨0⟩,
       .func .pair [.metaVar ⟨1⟩, .const "tag"]]]]] := rfl

/-- So is the equation's. -/
example : axioms.map (·.rule.toString) =
    ["second(h(pair(?0, ?1))) → ?1", "fst(pair(?0, ?1)) → ?0", "snd(pair(?0, ?1)) → ?1"] := rfl

/-- **`hashed_tuple`**: the hash a step logs is the hash of the tuple it sends. -/
theorem hashed_tuple : Lemmas.hashed_tuple := by
  certify

/-- **`second_known`**: the attacker learns the second element of the hashed pair. -/
theorem second_known : Lemmas.second_known := by
  certify

/--
info: 'Tamalean.Test.Spthy.UnaryTuple.hashed_tuple' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hashed_tuple

/--
info: 'Tamalean.Test.Spthy.UnaryTuple.second_known' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms second_known

end UnaryTuple

end Tamalean.Test.Spthy
