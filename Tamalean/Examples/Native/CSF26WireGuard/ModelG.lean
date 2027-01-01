module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.SourceTables
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Metatheory.Theories

/-!
# Tamarin's WireGuard over additive Diffie–Hellman, received keys `'g'^e` (scratch)

`wireguard_csf26.spthy` is Tamarin's `examples/wireguard/wireguard.spthy` as Giampietro, Sasse and
Basin proved it with their extension of Tamarin: `diffie-hellman-additive` in place of
`diffie-hellman`, their lemma order and attributes (the file's notice lists the changes).  No
lemma mentions `KU`, so every lemma is stated against the textbook attacker.

`wireguard_csf26_g.spthy` is the same model with the received ephemeral keys written `'g'^e`, as
that version writes them.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard.G

tamarin_theory_file "wireguard_csf26_g.spthy"

end Tamalean.Examples.Native.CSF26WireGuard.G
