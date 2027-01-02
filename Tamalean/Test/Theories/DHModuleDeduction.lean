module

public import Tamalean.Metatheory
public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model

/-!
# The built-in criteria over additive Diffie–Hellman, on its case study

Signed Diffie–Hellman over `diffie-hellman-additive` (`Tamalean/Examples/DHModule/Model.lean`):
its table is one part, a ring acting on a group merged over its powers, whose slice's checks the
kernel decides at the model, and its carrier computes the module (`fullCarrier`) and has the
construction laws.  The frontend declares for it the criteria of its table's parts
(`TableCriteria.ofTableParts`): they are sound with no hypothesis on the case study (`holds_iff`),
and `certify` proves a lemma over the traces they keep.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleDeduction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.DHModule
  Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Examples.DHModule.Dh

/-- The registry's pairing head, as the frontend declares it for a model with criteria. -/
def head : TransparentHead registry :=
  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩,
      AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],
    AttackerRules.kuApply protocolSig Fun.pair (by decide),
    TransparentHead.okB_of_split registry_split (by decide +kernel)⟩

/-- The kernel's part check recognizes the module's eight entries, its merge with a unit included,
and the table's part at them is a ring acting on a group merged over its powers. -/
example : (Theories.SymbolNormalizer.kindOf (perSymbol theorySymbols)
    [theorySymbols.add, theorySymbols.neg, theorySymbols.zero, theorySymbols.mult,
      theorySymbols.one, theorySymbols.exp, theorySymbols.neutral, theorySymbols.gmult] matches
    some (.ringAction ..)) = true := by decide +kernel

/-- The case study's table part, as the frontend declares it. -/
example : registryTableParts.parts = [⟨[Fun.add, Fun.neg, Fun.DH_zero, Fun.mult, Fun.one, Fun.exp,
    Fun.DH_neutral, Fun.gmult], some (.ringAction Fun.add Fun.neg Fun.DH_zero Fun.mult Fun.one
      Fun.exp Fun.DH_neutral Fun.gmult)⟩] := rfl

/-- Fresh names' evidence: their check of the rules, and the construction laws, from the table's
parts' check. -/
def construction : FreshNames.Construction registry :=
  Theories.TableCriteria.construction registryOverTheory registryTableParts
    registryTheoryCriteriaFull

/-- **The case study's carrier has the construction laws**. -/
theorem constructionLaws : registry.theory.ConstructionLaws := construction.laws

/-- **The case study's carrier computes the module.** -/
theorem fullCarrier : FullCarrier registry.theory theorySymbols :=
  ⟨_, rfl,
    (table_overAll theorySymbols).withDestructors _ _ _⟩

/-- The criteria the frontend declares for the case study, from its table's parts. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- **They are sound**, with no hypothesis on the case study: a bridgeable formula holds on every
trace exactly when it holds on the traces they keep. -/
theorem holds_iff {φ : TraceFormula protocolSig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry criteria := criteria.holds_iff hb

/--
info: 'Tamalean.Test.Theories.DHModuleDeduction.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms holds_iff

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
info: 'Tamalean.Test.Theories.DHModuleDeduction.constructionLaws' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms constructionLaws

theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify

end Tamalean.Test.Theories.DHModuleDeduction
