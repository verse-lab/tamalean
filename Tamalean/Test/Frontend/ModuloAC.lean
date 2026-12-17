module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# `rule (modulo AC)` is an intruder rule in Tamarin

At the top level of a theory, Tamarin reads `rule (modulo E) NAME:` as a protocol rule
(`protoRuleInfo`, `lib/theory/src/Theory/Text/Parser/Rule.hs:100–107`) and `rule (modulo AC)
NAME:` as an intruder rule (`intrRule`, `Rule.hs:159–162`, read by `addItems`,
`lib/theory/src/Theory/Text/Parser.hs:286`), whose name must be an intruder rule's (`c_f`,
`d_…`).  `tamarin-prover` 1.12.0 rejects `err_modulo_ac.spthy` with "invalid intruder rule name
'Echo'", and reads `err_modulo_ac_intruder.spthy`, whose rule is named `d_foo`, as a theory with an
intruder rule that logs `E(x)`.  The reader took both rules for protocol rules.

A file `tamarin-prover` saves has no such item: it prints a protocol rule as `rule (modulo E)`
and its variants modulo AC in a comment, and leaves the intruder rules out (`prettyClosedTheory`,
`lib/theory/src/ClosedTheory.hs:383–399`).  So the reader rejects `rule (modulo AC)`, with either
name: user-defined intruder rules are not supported.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.ModuloAC

open Tamalean.Metatheory Tamalean.Engine

/--
error: ../Spthy/spthy/err_modulo_ac.spthy:4:14: tamarin_theory_file: `rule (modulo AC)` declares an intruder rule in Tamarin, not a protocol rule: user-defined intruder rules are not supported (a protocol rule is `rule NAME:` or `rule (modulo E) NAME:`)
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_modulo_ac.spthy"

/--
error: ../Spthy/spthy/err_modulo_ac_intruder.spthy:4:14: tamarin_theory_file: `rule (modulo AC)` declares an intruder rule in Tamarin, not a protocol rule: user-defined intruder rules are not supported (a protocol rule is `rule NAME:` or `rule (modulo E) NAME:`)
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_modulo_ac_intruder.spthy"

end Tamalean.Test.Frontend.ModuloAC
