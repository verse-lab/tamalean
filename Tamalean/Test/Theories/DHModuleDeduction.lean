module

public import Tamalean.Metatheory
public import Tamalean.Examples.DHModule.Model

/-!
# The built-in criteria over the module, on the module's case study

Signed Diffie–Hellman over `diffie-hellman-additive` (`Tamalean/Examples/DHModule/Model.lean`)
passes the checks of the criteria over the module (`DHModule.DeductionRequirements`), which the
kernel decides, and its carrier has the construction laws, so that, modulo the two gaps
(`DHModule.ClosureGap`, `DHModule.OrderGap`), its lemmas over every trace may be proved over the
traces the criteria keep.  Both gaps reduce to the bases at `add` and `gmult`, under normal
deduction and under what the first pass keeps (`holds_iff_bases`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleDeduction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.DHModule
open Tamalean.Examples.DHModule.Dh

/-- The registry's pairing head, as the frontend declares it for a model with criteria. -/
def head : TransparentHead registry :=
  ⟨.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
      AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig .pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- **The case study passes the checks** of the criteria over the module. -/
def requirements : DeductionRequirements registry theorySymbols :=
  ⟨registryNormalConstruction, by decide +kernel, by decide +kernel, ⟨by decide +kernel⟩,
    by decide +kernel, by decide +kernel⟩

/-- **The case study's carrier has the construction laws** (Gap 3, closed). -/
theorem constructionLaws : registry.theory.ConstructionLaws :=
  constructionLaws_withDestructors theorySymbols (by decide) equationRules _ (by decide)

/-- Modulo the gaps, a bridgeable lemma of the case study holds on every trace exactly when it
holds on the traces the criteria keep. -/
example (h₁ : ClosureGap registry requirements.tests)
    (h₂ : OrderGap registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔
      φ.HoldsNonRedundant registry (requirements.criteria h₁ h₂ constructionLaws) :=
  requirements.holds_iff h₁ h₂ constructionLaws hb

/-- The same, with Gap 1 narrowed to its core. -/
example (h₁ : ClosureCore registry requirements.tests)
    (h₂ : OrderGap registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (requirements.criteria (closureGap_of_core requirements.normal rfl h₁) h₂
        constructionLaws) :=
  requirements.holds_iff_core h₁ h₂ constructionLaws hb

/-- The same, with both gaps narrowed to their cores. -/
example (h₁ : ClosureCore registry requirements.tests)
    (h₂ : OrderCore registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_cores h₁ h₂ constructionLaws hb

/-- The same, with Gap 1's core without its swapped case. -/
example (h₁ : ClosureCoreSwap registry requirements.tests)
    (h₂ : OrderCore registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_cores_swap h₁ h₂ constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.closureCore_of_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closureCore_of_swap

/-- **The case study's carrier computes the module's additive group.** -/
theorem moduleCarrier : ModuleCarrier registry.theory theorySymbols :=
  ⟨Tamalean.Examples.DHModule.Dh.rtheory, rfl,
    (rtheory_overModule theorySymbols).withDestructors _ _ _⟩

/-- The same, with Gap 1's core at the symbols other than `neg` and `zero`. -/
example (h₁ : ClosureCoreSwapAt registry requirements.tests
      fun g => g ≠ theorySymbols.neg ∧ g ≠ theorySymbols.zero)
    (h₂ : OrderCore registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_cores_at moduleCarrier (by decide +kernel) [head] h₁ h₂
    constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.closureCoreSwap_of_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.closureCoreSwap_of_at

/-- The same, with the closure at `add` reduced to its base (`AddBase`). -/
example (hbase : AddBase registry requirements.tests theorySymbols)
    (h₁ : ClosureCoreSwapAt registry requirements.tests
      fun g => g ≠ theorySymbols.add ∧ g ≠ theorySymbols.neg ∧ g ≠ theorySymbols.zero)
    (h₂ : OrderCore registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_cores_add moduleCarrier (by decide +kernel) [head] hbase h₁ h₂
    constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.closureCoreSwap_of_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.closureCoreSwap_of_base

/-- The same, with Gap 2's core narrowed to conclusions with a fresh name (`OrderCoreRest`). -/
example (hbase : AddBase registry requirements.tests theorySymbols)
    (h₁ : ClosureCoreSwapAt registry requirements.tests
      fun g => g ≠ theorySymbols.add ∧ g ≠ theorySymbols.neg ∧ g ≠ theorySymbols.zero)
    (h₂ : OrderCoreRest registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_rest moduleCarrier (by decide +kernel) [head] hbase h₁ h₂
    constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.orderCore_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms orderCore_of_rest

/-- **The case study's carrier computes the module's ring.** -/
theorem ringCarrier : RingCarrier registry.theory theorySymbols :=
  ⟨Tamalean.Examples.DHModule.Dh.rtheory, rfl,
    (rtheory_overRing theorySymbols).withDestructors _ _ _⟩

/-- The same, with the closure at `mult` proved from the core at `add`. -/
example (hadd : ClosureCoreSwapAt registry requirements.tests (· = theorySymbols.add))
    (h₁ : ClosureCoreSwapAt registry requirements.tests
      fun g => g ≠ theorySymbols.add ∧ g ≠ theorySymbols.neg ∧ g ≠ theorySymbols.zero ∧
        g ≠ theorySymbols.mult)
    (h₂ : OrderCoreRest registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_mult ringCarrier (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    [head] hadd h₁ h₂ constructionLaws hb

/-- The core at `add` from its base. -/
example (hbase : AddBase registry requirements.tests theorySymbols) :
    ClosureCoreSwapAt registry requirements.tests (· = theorySymbols.add) :=
  requirements.addCore_of_base ringCarrier (by decide +kernel) hbase

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.closureCoreSwap_of_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.closureCoreSwap_of_add

/-- **The case study's carrier computes the module.** -/
theorem fullCarrier : FullCarrier registry.theory theorySymbols :=
  ⟨Tamalean.Examples.DHModule.Dh.rtheory, rfl,
    (rtheory_overAll theorySymbols).withDestructors _ _ _⟩

/-- No core outside the module: its theory's symbols are the module's. -/
theorem outside : ClosureCoreSwapAt registry requirements.tests
    fun g => ¬ ModSym theorySymbols g :=
  requirements.closureCoreSwapAt_outside fun g hg => by
    cases g <;> first | rfl | exact absurd (by simp [ModSym, RingSym, theorySymbols]) hg

/-- The same, with the closures at `mult` and `exp` proved from the cores at `add` and `gmult`. -/
example (hadd : ClosureCoreSwapAt registry requirements.tests (· = theorySymbols.add))
    (hgm : ClosureCoreSwapAt registry requirements.tests (· = theorySymbols.gmult))
    (h₂ : OrderCoreRest registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_exp fullCarrier (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by decide +kernel) [head] hadd hgm outside h₂ constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.closureCoreSwap_of_add_gmult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.closureCoreSwap_of_add_gmult

/-- The same, with the closure at `gmult` proved from the core at `add` and its base. -/
example (hadd : ClosureCoreSwapAt registry requirements.tests (· = theorySymbols.add))
    (hbase : DeductionRequirements.GmultBase registry requirements)
    (h₂ : OrderCoreRest registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_gmult fullCarrier (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by decide +kernel) [head] hadd hbase outside h₂ constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.closureCoreSwap_of_add_gmultBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.closureCoreSwap_of_add_gmultBase

/-- The theory's symbols are the module's. -/
theorem modSyms (g : protocolSig.FunSym) (hg : requirements.normal.inT g = true) :
    ModSym theorySymbols g := by
  by_contra h
  have : requirements.normal.inT g = false := by
    cases g <;> first | rfl | exact absurd (by simp [ModSym, RingSym, theorySymbols]) h
  rw [this] at hg
  cases hg

/-- **Modulo the bases alone**: `AddBase` and `GmultBase` under normal deduction, and their Kept
forms under what the first pass keeps, which give what is left of Gap 2. -/
example (haddB : AddBase registry requirements.tests theorySymbols)
    (hgmB : DeductionRequirements.GmultBase registry requirements)
    (hkept : ∀ (fresh : Bool)
      (hF : fresh = true → DeductionOrder.FreshFacts registry requirements.tests),
      AddBaseM (requirements.kept [head] fresh hF) theorySymbols ∧
        DeductionRequirements.GmultBaseM registry requirements (requirements.kept [head] fresh hF))
    {φ : TraceFormula protocolSig} (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_bases fullCarrier (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by decide +kernel) [head] haddB hgmB hkept modSyms constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.holds_iff_bases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.holds_iff_bases

/-! Normal constructions are Tamarin's (N1): the application is its own normal form up to the
arrangement of an AC symbol's arguments.  `(x + y) * (x - y)` normalizes to `x*x - y*y`, so it is
no normal construction, and a sum known only by construction is one its last construction at
`add` built. -/

section Hidden

private abbrev x : protocolSig.GTerm := .fresh 0
private abbrev y : protocolSig.GTerm := .fresh 1

example : normalApp registry.theory theorySymbols.mult
    [registry.theory.normTerm (.func theorySymbols.add [x, y]),
      registry.theory.normTerm (.func theorySymbols.add [x, .func theorySymbols.neg [y]])] =
      false := by
  decide +kernel

example : normalApp registry.theory theorySymbols.add [y, x] = true := by
  decide +kernel

end Hidden

/--
info: 'Tamalean.Metatheory.Theories.DHModule.orderGap_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms orderGap_of_core

/--
info: 'Tamalean.Metatheory.Theories.DHModule.closureGap_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closureGap_of_core

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.holds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.holds_iff

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.holds_of_holdsNonRedundant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.holds_of_holdsNonRedundant

/--
info: 'Tamalean.Test.Theories.DHModuleDeduction.constructionLaws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms constructionLaws

end Tamalean.Test.Theories.DHModuleDeduction
