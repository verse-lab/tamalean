module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.SourceTables

/-!
# Proofs checked by compiled code (`tamalean.check "native"`)

`Tamalean/Examples/Native/` holds every proof that rests on Lean's compiler: the theorems whose
plans or traces compiled code checks, as `native_decide` does, rather than the kernel
(`set_option tamalean.check "native"`).  The proof is the same soundness theorem, applied to the
checker's result that compiled code computes, so each theorem also depends on the axiom
`native_decide` adds for it (`#print axioms` lists it).  The axiom gate lets the declarations of
this folder, and no others, depend on such axioms (`scripts/guards/AxiomGate.lean`), and CI
rejects the option elsewhere.

This file exercises the option on MinimalPSK: a plan `certify` finds, the closing plan of a step
tactic, the trace of an exists-trace lemma, and the checks of a source table.  It is in the
library `Tamalean.Examples.Native`, which `lake build` builds, so every pull request does.  The
folder's other proofs are the WireGuard example's (`WireGuard/`), all of which compiled code
checks: a library of its own, `Tamalean.Examples.Native.WireGuard`, which only the nightly build
builds.
-/

public section

namespace Tamalean.Examples.Native.Minimal

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

set_option tamalean.check "native" in
/-- Full nonce secrecy, the plan `certify` finds checked by compiled code. -/
theorem nonceSecrecy : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

set_option tamalean.check "native" in
/-- A nonce is registered once: the closing plan of the step tactic `refute`, checked by compiled
code. -/
theorem registerUnique :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  refute

set_option tamalean.check "native" in
/-- A run can finish: the trace `certify` builds, checked by compiled code. -/
theorem finishReachable :
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-! **A source table checked by compiled code**: the table of one goal, `KU(h(?0))`, whose entry's
plan check (`hTable.entry0_checks`) compiled code makes, so the table's certificate rests on the
axiom it adds.  The statements are those the kernel mode makes. -/

set_option tamalean.check "native" in
source_table hTable for registry goals [.func .h [.metaVar ⟨0⟩]]

/-- The certificate of each entry of the table, over the traces the criteria keep. -/
example : ∀ e ∈ hTable, e.CheckedOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).checkerData
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  hTable.checked

end Tamalean.Examples.Native.Minimal
