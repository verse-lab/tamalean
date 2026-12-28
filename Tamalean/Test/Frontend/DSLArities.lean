module

public import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Test.Spthy.MinimalSpthy

/-!
# The property DSL checks arities

`tamarinFormula` checks every action and every function application against
the signature's `actionArity` and `funArity`, as the `.spthy` reader does against its tables.
Without the check, an action applied to another number of arguments than its arity elaborates to
an atom that matches no action of a trace, so the lemma holds vacuously: `certify` proved both
statements below, over `minimal.spthy`, where `Secret` is ternary and `senc` binary.  The first one
reads "a secret is never sent", which is false for `minimal.spthy` (after `Reveal_psk` the attacker
sends its own nonce under the key).

Tamarin's parser rejects a function symbol applied to another number of arguments (`lookupArity`
and `naryOpApp`, `lib/theory/src/Theory/Text/Parser/Term.hs:61–99`), and its wellformedness check
reports an action of a lemma used with another arity than in the rules (`factUsage`,
`lib/theory/src/Theory/Tools/Wellformedness.hs:712–763`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.DSLArities

open Tamalean.Metatheory Tamalean.Engine Tamalean.Test.Spthy.MinimalExample

-- An action applied to one argument; `Secret` is ternary.
/--
error: `Secret` is an action of arity 3, applied here to 1 argument(s): an action atom with another number of arguments matches no action of a trace, so the lemma would hold vacuously (Tamarin's wellformedness check reports it)
-/
#guard_msgs in
example : Prop := model.Holds (tamarinFormula All s #i. Secret(s) @ #i ==> not (Ex #j. K(s) @ #j))

-- A function symbol applied to one argument; `senc` is binary.
/--
error: `senc` is a function symbol of arity 2, applied here to 1 argument(s) (Tamarin's parser rejects this)
-/
#guard_msgs in
example : Prop :=
  model.Holds (tamarinFormula All a b s #i. Secret(a, b, s) @ #i ==> not (Ex #j. K(senc(s)) @ #j))

-- The same in an antecedent, and in a formula stated against the registry's attacker.
/--
error: `Running` is an action of arity 3, applied here to 2 argument(s): an action atom with another number of arguments matches no action of a trace, so the lemma would hold vacuously (Tamarin's wellformedness check reports it)
-/
#guard_msgs in
example : TraceFormula protocolSig :=
  tamarinFormula All a b #i. Running(a, b) @ #i ==> Ex #j. Reveal(a) @ #j

/--
error: `h` is a function symbol of arity 1, applied here to 2 argument(s) (Tamarin's parser rejects this)
-/
#guard_msgs in
example : Prop := ModuloTheory.Holds registry
  (tamarinFormula All a b s #i. Secret(a, b, s) @ #i ==> not (Ex #j. K(h(s, s)) @ #j))

-- With the arities right, the statement elaborates; a tuple is `pair` with its two arguments.
example :
    model.Holds
      (tamarinFormula All a b s #i. Secret(a, b, s) @ #i ==> Ex #j. K(⟨a, senc(s, h(b))⟩) @ #j) =
    model.Holds
      (.allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩ (.allT ⟨0⟩ (.imp
        (.action (.ProtoAction .Secret [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
        (.exT ⟨1⟩ (.action (.K (.func ModelFun.pair [.metaVar ⟨0⟩,
          .func ModelFun.senc [.metaVar ⟨2⟩, .func ModelFun.h [.metaVar ⟨1⟩]]])) ⟨1⟩))))))) := rfl

end Tamalean.Test.Frontend.DSLArities
