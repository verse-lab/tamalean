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
# Tamarin's WireGuard over additive Diffie–Hellman (scratch)

`wireguard_csf26.spthy` is Tamarin's `examples/wireguard/wireguard.spthy` as Giampietro, Sasse and
Basin proved it with their extension of Tamarin: `diffie-hellman-additive` in place of
`diffie-hellman`, their lemma order and attributes (the file's notice lists the changes).  No
lemma mentions `KU`, so every lemma is stated against the textbook attacker.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.CSF26WireGuard

tamarin_theory_file "wireguard_csf26.spthy"

end Tamalean.Examples.Native.CSF26WireGuard
