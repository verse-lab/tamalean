module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# WireGuard over additive Diffie–Hellman, read from its `.spthy` file

`wireguard_additive.spthy` is WireGuard's model (`Examples/Native/WireGuard/wireguard.spthy`) with
`builtins: diffie-hellman-additive` in place of `builtins: diffie-hellman`.  Nothing else changed
but its notice.  The model uses only `'g'` and `^` of the builtin, which the module has too.

The model is read as WireGuard's is: the lemma `sources`, which mentions `KU`, over the model's
non-redundant traces (`restating_non_redundant [sources]`).  The module's built-in criteria give
those traces.  The lemmas are against the textbook attacker, as every model's are.

The variant is a benchmark of the module: it measures how far `certify` gets on a real protocol
over it.  `Lemmas.lean` proves the two loop lemmas.  Over the module the other lemmas run out of
fuel at WireGuard's fuel: an equation between a free constructor and `exp`, such as
`pair(a, b) = exp(g, x)`, stays open where it cannot hold, and the chains of `add` and `neg`
deconstructions are not cut.  `source_table with [sources]` does not finish within an hour, so
the searches read the exposure analysis's sources, the model's default.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.WireGuardAdditive

tamarin_theory_file "wireguard_additive.spthy" restating_non_redundant [sources]

end Tamalean.Examples.Native.WireGuardAdditive
