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
`refute`, `chase` and `rclose`), and who checks each step of a step tactic and each entry's plan of
a table `source_table` emits: `"kernel"`, the default, the kernel; `"native"`, compiled code, as
`native_decide` does, so the proof relies on the Lean compiler; `"none"`, nobody: the goal is closed
with `sorry`, and a step's check and an entry's are `sorry`, so the declaration warns that it uses
`sorry`.

Under `"kernel"`, `tamalean.settle` says how the proof is built: `"slice"`, the default, has the
kernel run each reduction of the plan on the constraints a frame names
(`Tamalean/Engine/Tactics/FramedCheck.lean`, which the file imports with the theorems of
`FramedSound.lean`); `"trial"` and `"off"` have it run each reduction on the whole context.  A plan
of one leaf, a plan with a leaf left to Lean's context, a plan whose settling gave no pieces (the
guard's fallback), and a file without those imports are checked on the whole context too, which
the trace class `tamalean.kernelPieces` reports.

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
/-- A nonce is registered once, by step tactics: nobody checks the steps, each its move and the
search's simplification after it, which closes the goal at the second. -/
example :
    model.Holds (tamarinFormula
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  origin Register #1
  origin Register #0

-- The table of `KU(h(?0))`, its entry's plan checked by nobody; the table is not kept.
/--
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option tamalean.check "none" in
run_cmd Lean.withoutModifyingEnv do
  Lean.Elab.Command.elabCommand (← `(command| source_table T for registry goals [hashP (mv 0)]))

/-! ## `"kernel"` -/

#guard_msgs in
set_option tamalean.check "kernel" in
/-- Full nonce secrecy, the plan checked by the kernel with a frame (`checkFramedFrom`). -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
set_option tamalean.settle "slice" in
/-- Full nonce secrecy, the plan as found settled by its read trace (`tamalean.settle "slice"`,
`Search.sliceSettled`), its pieces handed to the framed check. -/
theorem nonceSecrecy_sliced : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

-- the axioms of an ordinary proof
/-- info: 'Tamalean.Test.Tactics.CheckModes.nonceSecrecy_sliced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonceSecrecy_sliced

#guard_msgs in
set_option tamalean.settle "trial" in
/-- `tamalean.settle "trial"`: the search's own settling, and the kernel checks the plan without a
frame (`checkLeafPlan`). -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-! `tamalean.settle "slice"` for a file, and one lemma of it checked without a frame: each lemma
takes the pieces of its own plan only. -/
section SliceFile
set_option tamalean.settle "slice"

#guard_msgs in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

#guard_msgs in
set_option tamalean.settle "trial" in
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
settling's, whose acceptance is proved (`guardedSettling_cases`,
`Metatheory/Search/FramedAccept.lean`).  Here, at the level of the functions, the guarded settling
is given the read trace's framed answer with every frame replaced by `lean`, which the framed
checker accepts only with the piece's start as its one leaf: it answers with the search's own
settling's plan, with no pieces, and says why; given the read trace's answer as it is
(`Search.sliceSettled`), it answers with the slice and its pieces.  The search runs from the
leaf `refute_enter` leaves, with the data the step tactics read there (`stepData`) under the
defaults, under which the search's own settling hands up the plan as found. -/

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
  Tamalean.Engine.Refutation.Checker in
/-- The read trace's framed answer (`Search.sliceFramer`), every frame replaced by `lean`,
guarded. -/
def corruptSliceSettled {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig) :
    Settling Sig :=
  guardedSettling (fun ctx p => (sliceFramer 4 sliceSettledBound registry D ctx p).map fun c =>
    { c with pieces := c.pieces.map fun pc => { pc with frame := .lean } }) registry D

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
  Tamalean.Engine.Refutation.Checker in
/-- **What the settling `s` makes of the plan the search finds at `ctx`**, against the search's
own settling (`certifyStaged`): the nodes of the plan it answers with, whether that is the plan of
the search's own settling, whether it comes with pieces, and why the framed answer was not taken. -/
def guardOutcome {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (D : CriteriaData Sig) (s : Settling Sig) (fuel : Nat) (ctx : Ctx Sig) : String :=
  match certifyStagedWith s registry D [] fuel ctx "" none [],
      certifyStaged registry D [] fuel ctx "" none [] with
  | .found settle, .found own =>
      let (a, b) := (settle (), own ())
      match a.encode (), b.encode () with
      | .plan d, .plan e =>
          s!"a plan of {d.nodes} nodes, the search's own settling's: \
            {reprStr d.plan == reprStr e.plan}; pieces: {(a.framed ()).isSome}; not taken: \
            {(a.fallback ()).getD "-"}"
      | _, _ => "no plan encoded"
  | _, _ => "no plan found"

/--
info: the read trace's answer, every frame `lean`: a plan of 86 nodes, the search's own settling's: true; pieces: false; not taken: the framed check of the piece at [] fails
---
info: the read trace's answer: a plan of 46 nodes, the search's own settling's: false; pieces: true; not taken: -
-/
#guard_msgs in
set_option linter.unusedTactic false in
open Lean Meta Elab Tactic in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter
  run_tac do
    let g ← getMainGoal
    g.withContext do
      let (_, registry, _, ctx) ← parseInteractiveGoal g
      let ⟨D, _⟩ ← stepData "guardOutcome" registry
      for (what, s) in [("the read trace's answer, every frame `lean`", ``corruptSliceSettled),
          ("the read trace's answer", sliceSettledName)] do
        let e ← instantiateMVars (← mkAppM ``guardOutcome
          #[registry, D, ← mkAppM s #[registry, D], mkNatLit 26, ctx])
        logInfo m!"{what}: {← unsafe evalExpr String (mkConst ``String) e}"
  certify_leaf

-- the plan the search's own settling gives under `tamalean.settle "off"`: the plan as found
/--
info: certify: plan of 84 nodes, 14 leaves, all by a reflected closer: freshTwiceClash ×10, syntactic ×3, clashEquation ×1, 1 eager splits, 1 merges, checked over non-redundant traces
---
info: certify: census: substitute 23, substituteSlot 16, freshUnique 10, solveAction 8, nodeEq 6, solvePremise 2, decomposeFormula 1, edgeUnique 1, kuImplicit 1, kuUnique 1, openExistsAction 1; 10 substitute steps right after a source case or table entry; 61 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.settle "off" in
set_option tamalean.certifyStats true in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-- error: tamalean.settle: no value "slices"; the values are "slice" (the default), "trial" and "off" -/
#guard_msgs in
set_option tamalean.settle "slices" in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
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
