module

public import Tamalean
public import Tamalean.Test.Redundancy.Slices
meta import Tamalean
meta import Tamalean.Test.Redundancy.Slices

/-!
# Criteria from a closure whose block is chosen

A theory's closure states that a block exists (`LocalClosure.exists_block`); the criteria built
from it carry no block, so they compile however the closure is proved.  Here the sum's closure in
the model of `Slices.lean` is given a block picked by `Classical.choice` (`chosenBlock`), which
the compiler cannot run.  The criteria from it compile all the same, and `certify` proves, over
the traces they keep, that a vote is published once, and that a trace with a vote exists.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.ChosenClosure

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories
open Tamalean.Test.Redundancy.Slices
open Tamalean.Test.Redundancy.Slices.SumTally

/-- **A block for the sum, chosen** among those its closure has for the tests `D`: no code
computes it. -/
noncomputable def chosenBlock {D : TheoryDeduction protocolSig} (hD : D.AgreesOn sumSlice.tests)
    (hl : D.LandsOff registry.theory sumSlice.tests) :
    GDetailedTrace protocolSig → protocolSig.FunSym → List protocolSig.GTerm →
      GDetailedTrace protocolSig :=
  Classical.choose (sumSlice.closure.exists_block hD hl)

/-- **The sum's closure with the chosen block**, compiled although its block is not. -/
def chosenClosure : LocalClosure registry sumSlice.tests where
  exists_block hD hl :=
    ⟨chosenBlock hD hl, Classical.choose_spec (sumSlice.closure.exists_block hD hl)⟩

/-- The sum's slice with that closure. -/
def chosenSlice : Slice registry [pairingHead] := { sumSlice with closure := chosenClosure }

/-- With the tally's. -/
def chosenSlices : Slice registry [pairingHead] := chosenSlice.union tallySlice disjoint

section Chosen

local instance (priority := high) chosenCriteria : HasRedundancyCriteria registry where
  criteria := chosenSlices.deductionCriteria facts

local instance (priority := high) : Refutation.Checker.ReductionEvidence
    (HasRedundancyCriteria.criteria (registry := registry)) :=
  chosenSlices.deductionEvidence facts (.ofSplit registry_split)

local instance (priority := high) : Refutation.Checker.ReductionEvidenceSound
    (HasRedundancyCriteria.criteria (registry := registry)) :=
  chosenSlices.deductionEvidence_sound facts (.ofSplit registry_split)

/- The sum's table is a test theory's code, which no library precompiles, so the search runs it
interpreted, which the check of the test library refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false

/-- **A vote is published once.** -/
theorem once :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All v #i #j. Secret(v) @ #i & Secret(v) @ #j ==> #i = #j) := by
  certify

/-- **A vote is published** in a trace the criteria keep: the trace `certify` builds is checked
through the bridge, which reads the criteria's elimination, a fact. -/
theorem published :
    ModuloTheory.SatNonRedundant registry
      (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Secret [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

end Chosen

end Tamalean.Test.Redundancy.ChosenClosure
