module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `tamalean.nativeCheck` — the development mode

With `set_option tamalean.nativeCheck true`, a tactic that closes a goal with a plan (`certify`,
`certify_leaf`, `close_suffix`, `saturate`, `refute`, bare `chase` when it closes the leaf,
`rclose`) has compiled code check the plan, as `native_decide` does, instead of the kernel.  The
search and the plan are the same; only who checks the plan changes.  The proof then depends on
the Lean compiler — `#print axioms` lists a `native_decide` axiom — and every use logs a warning.

Only `example`s use the option here, so no theorem of the library depends on the compiler.
Measured on nonce secrecy below (`lake lean`, Tamalean.Core compiled): the search takes 0.5 s either
way; the kernel checks `certify`'s plan in 11.5 s, compiled code in under 0.1 s.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.NativeCheck

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/--
warning: tamalean.nativeCheck: this proof relies on the Lean compiler (development mode)
-/
#guard_msgs in
set_option tamalean.nativeCheck true in
/-- Full nonce secrecy, the plan checked by compiled code. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/--
warning: tamalean.nativeCheck: this proof relies on the Lean compiler (development mode)
-/
#guard_msgs in
set_option tamalean.nativeCheck true in
/-- A step tactic's closing plan goes the same way. -/
example :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  refute

end Tamalean.Test.Tactics.NativeCheck
