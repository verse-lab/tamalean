module

public import Tamalean.Metatheory
public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model

/-!
# The built-in criteria over the module, on the module's case study

Signed Diffie–Hellman over `diffie-hellman-additive` (`Tamalean/Examples/DHModule/Model.lean`)
passes the checks of the criteria over the module (`DHModule.DeductionRequirements`), which the
kernel decides, and its carrier has the construction laws, so that, modulo the two gaps
(`DHModule.ClosureGap`, `DHModule.OrderGap`), its lemmas over every trace may be proved over the
traces the criteria keep.  Both gaps are proved for a theory whose symbols are the module's, so
the case study's soundness has no hypothesis (`holds_iff_module`), and `certify` proves a lemma
with the criteria the frontend declares.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleDeduction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.DHModule
  Tamalean.Metatheory.Theories.NormalForm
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
info: 'Tamalean.Metatheory.Theories.NormalForm.closureCore_of_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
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
  requirements.holds_iff_cores_at moduleCarrier.group (by decide +kernel) (notFollows_group _) [head] h₁ h₂
    constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.Requirements.closureCoreSwap_of_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Requirements.closureCoreSwap_of_at

/-- The same, with the closure at `add`, `neg` and `zero` proved. -/
example (h₁ : ClosureCoreSwapAt registry requirements.tests
      fun g => g ≠ theorySymbols.add ∧ g ≠ theorySymbols.neg ∧ g ≠ theorySymbols.zero)
    (h₂ : OrderCore registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_cores_add moduleCarrier.group (by decide +kernel) (notFollows_group _) [head] h₁ h₂
    constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.Requirements.closureCoreSwap_of_others' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Requirements.closureCoreSwap_of_others

/-- The same, with Gap 2's core narrowed to conclusions with a fresh name (`OrderCoreRest`). -/
example (h₁ : ClosureCoreSwapAt registry requirements.tests
      fun g => g ≠ theorySymbols.add ∧ g ≠ theorySymbols.neg ∧ g ≠ theorySymbols.zero)
    (h₂ : OrderCoreRest registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_rest moduleCarrier (by decide +kernel) [head] h₁ h₂
    constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.orderCore_of_rest' depends on axioms: [propext, Classical.choice, Quot.sound]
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
  requirements.holds_iff_mult ringCarrier.ring (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel) (notFollows_ring _)
    [head] hadd h₁ h₂ constructionLaws hb

/-- The core at `add`. -/
example : ClosureCoreSwapAt registry requirements.tests (· = theorySymbols.add) :=
  requirements.addCore ringCarrier.ring (notFollows_ring _) (by decide +kernel)

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.Requirements.closureCoreSwap_of_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Requirements.closureCoreSwap_of_add

/-- **The case study's carrier computes the module.** -/
theorem fullCarrier : FullCarrier registry.theory theorySymbols :=
  ⟨Tamalean.Examples.DHModule.Dh.rtheory, rfl,
    (rtheory_overAll theorySymbols).withDestructors _ _ _⟩

/-- No core outside the module: its theory's symbols are the module's. -/
theorem outside : ClosureCoreSwapAt registry requirements.tests
    fun g => ¬ ModSym theorySymbols g :=
  requirements.closureCoreSwapAt_outside fun g hg => by
    cases g <;> first | rfl | exact absurd (by simp [ModSym, Theories.DHModule.RingSym, theorySymbols]) hg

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

/-- The same, with the cores at every symbol of the module proved. -/
example (h₁ : ClosureCoreSwapAt registry requirements.tests fun g => ¬ ModSym theorySymbols g)
    (h₂ : OrderCoreRest registry requirements.tests [head]) {φ : TraceFormula protocolSig}
    (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_outside fullCarrier (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by decide +kernel) [head] h₁ h₂ constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.closureCoreSwap_of_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.closureCoreSwap_of_outside

/-- The theory's symbols are the module's. -/
theorem modSyms (g : protocolSig.FunSym) (hg : requirements.normal.inT g = true) :
    ModSym theorySymbols g := by
  by_contra h
  have : requirements.normal.inT g = false := by
    cases g <;> first | rfl | exact absurd (by simp [ModSym, Theories.DHModule.RingSym, theorySymbols]) h
  rw [this] at hg
  cases hg

/-- **Soundness, with no gap left**: over the case study, a bridgeable lemma holds over every
trace iff it holds over the traces the criteria keep. -/
example {φ : TraceFormula protocolSig} (hb : φ.bridgeableB = true) :=
  requirements.holds_iff_module fullCarrier (fun _ h => by
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel)
    (by decide +kernel) [head] modSyms constructionLaws hb

/--
info: 'Tamalean.Metatheory.Theories.DHModule.DeductionRequirements.holds_iff_module' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DeductionRequirements.holds_iff_module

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
info: 'Tamalean.Metatheory.Theories.NormalForm.orderGap_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms orderGap_of_core

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.closureGap_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closureGap_of_core

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.Requirements.holds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Requirements.holds_iff

/--
info: 'Tamalean.Metatheory.Theories.NormalForm.Requirements.holds_of_holdsNonRedundant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Requirements.holds_of_holdsNonRedundant

/--
info: 'Tamalean.Test.Theories.DHModuleDeduction.constructionLaws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms constructionLaws

/-! The frontend declares the criteria for the model (`registryModuleRequirements`), and `certify`
proves its agreement lemma over the traces they keep. -/

example : HasRedundancyCriteria registry := inferInstance

theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify

end Tamalean.Test.Theories.DHModuleDeduction
