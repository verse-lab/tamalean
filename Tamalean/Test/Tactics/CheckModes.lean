module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `tamalean.check` — who checks the search's answer

`set_option tamalean.check` says who checks what the search found, where a tactic closes a goal by
it (`certify`, `certify_all_traces`, `certify_leaf`, and the plans of `close_suffix`, `saturate`,
`refute`, `chase` and `rclose`): `"kernel"`, the default, which every other test and every
example uses; `"native"`, compiled code, as `native_decide` does, the plan not settled and checked
whole, so the proof relies on the Lean compiler, and every use logs a warning; `"none"`, nobody:
the goal is closed with `sorry`, so the declaration warns that it uses `sorry`.

This is the one file that sets the option to `"native"` or `"none"` (CI rejects it elsewhere), and
only in `example`s, so no theorem of the library depends on the compiler or on `sorry`.
-/

public section

namespace Tamalean.Test.Tactics.CheckModes

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-! ## `"native"` -/

/--
warning: tamalean.check "native": this proof relies on the Lean compiler
-/
#guard_msgs in
set_option tamalean.check "native" in
/-- Full nonce secrecy, the plan checked by compiled code. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/--
warning: tamalean.check "native": this proof relies on the Lean compiler
-/
#guard_msgs in
set_option tamalean.check "native" in
/-- A step tactic's closing plan goes the same way. -/
example :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  refute

/--
warning: tamalean.check "native": this proof relies on the Lean compiler
-/
#guard_msgs in
set_option tamalean.check "native" in
/-- The trace of an exists-trace lemma, checked by compiled code. -/
example :
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-! ## `"none"` -/

/--
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option tamalean.check "none" in
/-- Full nonce secrecy, the plan found and checked by nobody. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/--
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option tamalean.check "none" in
/-- The trace of an exists-trace lemma, checked by nobody. -/
example :
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-! ## Any other value -/

/--
error: tamalean.check: no mode "kernels"; the modes are "kernel" (the default), "native" and "none"
-/
#guard_msgs in
set_option tamalean.check "kernels" in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

end Tamalean.Test.Tactics.CheckModes
