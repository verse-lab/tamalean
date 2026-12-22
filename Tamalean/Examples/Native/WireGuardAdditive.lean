module

public import Tamalean.Examples.Native.WireGuardAdditive.Model
public import Tamalean.Examples.Native.WireGuardAdditive.Oracle
public import Tamalean.Examples.Native.WireGuardAdditive.Lemmas

/-!
# WireGuard over additive Diffie–Hellman

WireGuard's model over `builtins: diffie-hellman-additive` (`Model.lean`), WireGuard's oracle over
it (`Oracle.lean`), and the lemmas `certify` proves (`Lemmas.lean`).  A benchmark of the module;
the model's documentation says what the other lemmas meet.
-/
