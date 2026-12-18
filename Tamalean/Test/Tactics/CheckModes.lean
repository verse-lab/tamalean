module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Tactics.FramedCheck
public import Tamalean.Metatheory.Proof.Checker.FramedSound
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Engine.Tactics.FramedCheck

/-!
# `tamalean.check` — who checks the search's answer

`set_option tamalean.check` says who checks what the search found, where a tactic closes a goal by
it (`certify`, `certify_all_traces`, `certify_leaf`, and the plans of `close_suffix`, `saturate`,
`refute`, `chase` and `rclose`): `"framed"`, the default, the kernel, each reduction of the plan
run on the constraints a frame names (`Tamalean/Engine/Tactics/FramedCheck.lean`, which the file
imports with the theorems of `FramedSound.lean`; a plan of one leaf, a plan with a leaf left to
Lean's context, a plan whose settling gave no pieces (any `tamalean.settle` but `"slice"`, and
the guard's fallback), and a file without those imports are checked as under `"kernel"`, which
the trace class `tamalean.kernelPieces` reports); `"kernel"`, the kernel, each
reduction on the whole context; `"native"`, compiled code, as `native_decide` does, the plan not
settled, so the proof relies on the Lean compiler; `"none"`,
nobody: the goal is closed with `sorry`, so the declaration warns that it uses `sorry`.

The theorems that use `"native"` are in `Tamalean/Examples/Native/`, whose declarations alone may
depend on the axioms it adds (`scripts/guards/AxiomGate.lean`).  This is the one file that sets
the option to `"none"` (CI rejects it elsewhere), and only in `example`s, so no theorem depends on
`sorry`.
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

/-! ## `"framed"` -/

#guard_msgs in
set_option tamalean.check "framed" in
/-- Full nonce secrecy, the plan checked by the kernel with a frame (`checkFramedFrom`). -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
set_option tamalean.check "framed" in
set_option tamalean.settle "off" in
set_option tamalean.settleWith "Tamalean.Engine.Refutation.Search.sliceSettled" in
/-- Full nonce secrecy, the plan as found settled by its read trace (`Search.sliceSettled`), its
pieces handed to the framed check. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
set_option tamalean.check "framed" in
set_option tamalean.settle "slice" in
/-- Full nonce secrecy, the plan as found settled by its read trace (`tamalean.settle "slice"`,
`Search.sliceSettled`), its pieces handed to the framed check. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
set_option tamalean.settle "slice" in
set_option tamalean.check "kernel" in
/-- `tamalean.settle "slice"` where the kernel checks the plan without a frame: settled as under
`"auto"`. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-! `tamalean.settle "slice"` for a file, and one lemma of it checked without a frame: each lemma
takes the pieces of its own plan only. -/
section SliceFile
set_option tamalean.settle "slice"
set_option tamalean.check "framed"

#guard_msgs in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
set_option tamalean.check "kernel" in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

end SliceFile

/-! ### The guard on a framed answer

A settling that proposes a framed answer takes it through a guard (`Search.guardedSettling`,
`Engine/Search/FramedGuard.lean`): compiled code runs the framed checker on every piece, and the
answer is the framed one only where every piece's equation holds, and else the search's own
settling's, whose acceptance is proved (`Metatheory/Search/FramedAccept.lean`).  Here a settling for the
test proposes the read trace's framed answer with every frame replaced by `lean`, which the framed
checker accepts only with the piece's start as its one leaf: the guard fails, the trace says so,
and the lemma is proved by the plan of the search's own settling (under `tamalean.settle "off"`, as
`tamalean.settle "slice"` runs the search, the plan as found), which comes with no pieces and so is
checked as under `"kernel"`. -/

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
  Tamalean.Engine.Refutation.Checker in
/-- The read trace's framed answer (`Search.sliceFramer`), every frame replaced by `lean`, guarded.
Defined here, so interpreted: the examples that settle with it lift `tamalean.searchCompiled`. -/
def corruptSliceSettled {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig) :
    Settling Sig :=
  guardedSettling (fun ctx p => (sliceFramer 4 sliceSettledBound registry D ctx p).map fun c =>
    { c with pieces := c.pieces.map fun pc => { pc with frame := .lean } }) registry D

/--
trace: [tamalean.kernelPieces] certify: the framed answer the settling proposed is not taken (the framed check of the piece at [] fails); the plan is the search's own settling's
[tamalean.kernelPieces] certify: no frame for the plan of 84 nodes (its settling gave no pieces); the kernel checks it without
[tamalean.kernelPieces] certify: tamalean.check "framed": the plan of 84 nodes is checked as under "kernel" (no framed checker imported, or no frame)
-/
#guard_msgs in
set_option trace.tamalean.kernelPieces true in
set_option tamalean.check "framed" in
set_option tamalean.settle "off" in
set_option tamalean.settleWith "Tamalean.Test.Tactics.CheckModes.corruptSliceSettled" in
set_option tamalean.searchCompiled false in
/-- Full nonce secrecy, the framed answer proposed failing the guard: proved by the plan of the
search's own settling. -/
theorem nonceSecrecy_guardFails : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

-- the plan the search's own settling gives under `tamalean.settle "off"` (below): the plan as found
/--
info: certify: plan of 84 nodes, 14 leaves, all by a reflected closer: freshTwiceClash ×10, syntactic ×3, clashEquation ×1, 1 eager splits, 1 merges, checked over non-redundant traces
---
info: certify: census: substitute 23, substituteSlot 16, freshUnique 10, solveAction 8, nodeEq 6, solvePremise 2, decomposeFormula 1, edgeUnique 1, kuImplicit 1, kuUnique 1, openExistsAction 1; 10 substitute steps right after a source case or table entry; 61 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.check "framed" in
set_option tamalean.settle "off" in
set_option tamalean.settleWith "Tamalean.Test.Tactics.CheckModes.corruptSliceSettled" in
set_option tamalean.searchCompiled false in
set_option tamalean.certifyStats true in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/--
info: certify: plan of 84 nodes, 14 leaves, all by a reflected closer: freshTwiceClash ×10, syntactic ×3, clashEquation ×1, 1 eager splits, 1 merges, checked over non-redundant traces
---
info: certify: census: substitute 23, substituteSlot 16, freshUnique 10, solveAction 8, nodeEq 6, solvePremise 2, decomposeFormula 1, edgeUnique 1, kuImplicit 1, kuUnique 1, openExistsAction 1; 10 substitute steps right after a source case or table entry; 61 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.check "framed" in
set_option tamalean.settle "off" in
set_option tamalean.certifyStats true in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

-- the axioms of an ordinary proof
/-- info: 'Tamalean.Test.Tactics.CheckModes.nonceSecrecy_guardFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonceSecrecy_guardFails

/-- error: tamalean.settle: no value "slices"; the values are "slice" (the default), "auto", "on" and "off" -/
#guard_msgs in
set_option tamalean.settle "slices" in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-! ## Any other value -/

/--
error: tamalean.check: no mode "kernels"; the modes are "framed" (the default), "kernel", "native" and "none"
-/
#guard_msgs in
set_option tamalean.check "kernels" in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

end Tamalean.Test.Tactics.CheckModes
