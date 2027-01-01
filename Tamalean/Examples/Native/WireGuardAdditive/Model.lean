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
# WireGuard over additive Diffie–Hellman, read from its `.spthy` file

`wireguard_additive.spthy` is WireGuard's model (`Examples/Native/WireGuard/wireguard.spthy`, whose
`Model.lean` gives its origin) with `builtins: diffie-hellman-additive` in place of
`builtins: diffie-hellman`; nothing else changed but its notice.  The model uses only `'g'` and
`^` of the builtin, which the additive builtin has too.

The model is read as WireGuard's is (`tamarin_theory_file … restating_non_redundant [sources]`):
the lemma `sources`, which mentions `KU`, over the model's non-redundant traces, the others
against the textbook attacker, modulo every equation of the file.  The command emits the model in
the namespace `WireGuard`, after the file's `theory WireGuard`, and registers the model's source
table and the table of its premise goals as the graph sources the tactics read.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.WireGuardAdditive

tamarin_theory_file "wireguard_additive.spthy" restating_non_redundant [sources]

end Tamalean.Examples.Native.WireGuardAdditive
