module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# MQV over the module, read from its `.spthy` file

`mqv.spthy` ports the MQV case study, with key confirmation, of Giampietro, Sasse and Basin,
"Beyond the Finite Variant Property: Extending Symbolic Diffie-Hellman Group Models" (CSF 2026),
from their artifact to the builtin `diffie-hellman-additive`; its notice lists the changes.  The
initiator with key `a` and share `'g'^x` and the responder with key `b` and share `'g'^y` compute
`(Y * pkB^mu(Y))^(x + a * mu(X))` and `(X * pkA^mu(X))^(y + b * mu(Y))`, one term modulo the
module, and confirm it with a message encrypted under it each.  The attacker can register a
public key for any key it knows.

The lemmas are the file's, against the textbook attacker, over every trace, modulo the module
and the model's equations.  `Lemmas.lean` proves `executable` by the honest run and refutes
`agreementI` by an unknown key-share attack; `Secrecy.lean` proves `secrecyI` and `secrecyR`.
`agreementR` is open: the search with `secrecyR` reaches the initiator's confirmation, whose key
equals the responder's, and runs out of fuel on chains of `add` deconstructions.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.MQVCase

tamarin_theory_file "mqv.spthy"

end Tamalean.Examples.DHModule.MQVCase
