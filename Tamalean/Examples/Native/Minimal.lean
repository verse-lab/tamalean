module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Proofs checked by compiled code (`tamalean.check "native"`)

`Tamalean/Examples/Native/` holds every proof that rests on Lean's compiler: the theorems whose
plans or traces compiled code checks, as `native_decide` does, rather than the kernel
(`set_option tamalean.check "native"`).  The proof is the same soundness theorem, applied to the
checker's result that compiled code computes, so each theorem also depends on the axiom
`native_decide` adds for it (`#print axioms` lists it).  The axiom gate lets the declarations of
this folder, and no others, depend on such axioms (`scripts/guards/AxiomGate.lean`), and CI
rejects the option elsewhere.

This file exercises the option on MinimalPSK: a plan `certify` finds, settled by its read trace
and checked in pieces with their frames (`tamalean.settle "slice"`, the default) or as found
(`"off"`), the closing plan of a step tactic, the steps of step tactics, and the trace of an
exists-trace lemma.  It is in the library `Tamalean.Examples.Native`, which `lake build` builds, so
every pull request does.  The folder's other proofs are the WireGuard example's (`WireGuard/`), all
of which compiled code checks: a library of its own, `Tamalean.Examples.Native.WireGuard`, which
only the nightly build builds.
-/

public section

open Tamalean.Spec

namespace Tamalean.Examples.Native.Minimal

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern Tamalean.Engine.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

set_option tamalean.check "native" in
/-- Full nonce secrecy, the plan `certify` finds checked by compiled code. -/
theorem nonceSecrecy : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

set_option tamalean.check "native" in
set_option tamalean.settle "off" in
/-- Full nonce secrecy, the plan `certify` finds checked whole and as found by compiled code. -/
theorem nonceSecrecy_asFound : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

set_option tamalean.check "native" in
/-- A nonce is registered once: the closing plan of the step tactic `refute`, checked by compiled
code. -/
theorem registerUnique :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  refute

set_option tamalean.check "native" in
/-- A nonce is registered once, by step tactics: compiled code computes each step's cases, and
checks the steps and the closer of the case the last one closes at once. -/
theorem registerUniqueSteps :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  origin Register 2
  origin Register 2
  collide 4

set_option tamalean.check "native" in
/-- A run can finish: the trace `certify` builds, checked by compiled code. -/
theorem finishReachable :
    model.Sat
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

end Tamalean.Examples.Native.Minimal
