module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `tamalean.check` — who checks the search's answer

`set_option tamalean.check` says who checks what the search found, where a tactic closes a goal by
it (`certify`, `certify_all_traces`, `certify_leaf`, and the plans of `close_suffix`, `saturate`,
`refute`, `chase` and `rclose`), and who checks each step of a step tactic and each entry's plan of
a table `source_table` emits: `"kernel"`, the default; `"native"`, compiled code, as
`native_decide` does, the plan not settled, so the proof relies on the Lean compiler; `"none"`,
nobody: the goal is closed with `sorry`, and a step's check and an entry's are `sorry`, so the
declaration warns that it uses `sorry`.

The theorems that use `"native"` are in `Tamalean/Examples/Native/`, whose declarations alone may
depend on the axioms it adds (`scripts/guards/AxiomGate.lean`).  This is the one file that sets
the option to `"none"` (CI rejects it elsewhere), and only in `example`s and in a table it does not
keep, so no declaration depends on `sorry`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Tactics.CheckModes

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-! ## `"native"`

The theorems that use `"native"` are in `Tamalean/Examples/Native/`.  Here: the cut of a deep
term that compiled code takes the plan in. -/

-- Compiled code takes the plan in definitions of bounded depth (`cutDeep`): a list literal nested
-- 10000 deep, which the kernel does not accept whole (deep recursion), becomes definitions that
-- compiled code evaluates.
#guard_msgs in
run_meta do
  let nat := Lean.mkConst ``Nat
  let deep := (List.range 10000).foldr
    (fun i t => Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) nat (Lean.mkNatLit i) t)
    (Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) nat)
  let (e, n) ← cutDeep deep
  unless n > 0 do throwError "the list was not cut"
  let len ← unsafe Lean.Meta.evalExpr Nat nat
    (Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero]) nat e)
  unless len == 10000 do throwError "the list has {len} elements"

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
    ModuloTheory.Sat registry.textbook
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/--
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option tamalean.check "none" in
/-- A nonce is registered once, by step tactics: nobody checks the steps, nor the closer of the
case the last one closes at once. -/
example :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  origin Register 2
  origin Register 2
  collide 4

-- The table of `KU(h(?0))`, its entry's plan checked by nobody; the table is not kept.
/--
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option tamalean.check "none" in
run_cmd Lean.withoutModifyingEnv do
  Lean.Elab.Command.elabCommand (← `(command| source_table T for registry goals [hashP (mv 0)]))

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
