module

public import Tamalean.Metatheory.Theories.DHModule.ClosureBuilt
public import Tamalean.Test.Theories.DHModuleDeduction
import all Tamalean.Test.Theories.DHModuleDeduction

/-!
# Multiplied normal forms made known, on additive Diffie–Hellman's case study

Both modes build from public names at the case study's registry (`Mode.BuildsPublic`), over the
criteria's tests and over tests that refuse the deconstructions at `add`, `neg` and `mult`; under
normal deduction, a block makes known a normal form all of whose monomials are multiplied
(`DHModule.closes_of_multiplied`).  The refusing tests and what they need are stated at any model
over the module, so that the test of the closures from the sum invariant uses them too.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleClosureBuilt

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.DHModule
  Tamalean.Metatheory.Theories.DHModule Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.DeductionOrder (FreshFacts)

/-! ## At a model -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
  (M : Theories.OverTheory Spec.Theories.DHModule.theory registry S)

/-- What the closures read of the model: its theory's symbols, normal construction's. -/
@[expose] def loc : DeductionLocal registry S := ⟨M.normal.inT, M.normal.split, M.normal.ok⟩

/-- The theory's symbols are the module's, where the kernel says so at the model. -/
theorem syms (h : (Sig.funSymbols.all fun g => M.normal.inT g == decide (g ∈ modSymbols S)) = true)
    (g : Sig.FunSym) : (loc M).inT g = true ↔ ModSym S g := by
  have hg := List.all_eq_true.mp h g (GTermSignature.funSymbols_complete _ g)
  rw [beq_iff_eq] at hg
  rw [show (loc M).inT g = M.normal.inT g from rfl, hg, decide_eq_true_iff, mem_modSymbols]

/-- The theory's tests at the model, refusing every deconstruction at `add`, `neg` and `mult`. -/
@[expose] def refusing : TheoryDeduction Sig :=
  { (loc M).tests with
    admits := fun g i u keys => !decide (g = S.add ∨ g = S.neg ∨ g = S.mult) &&
      (loc M).tests.admits g i u keys }

example {g : Sig.FunSym} (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) (i : Nat) (u : Sig.GTerm)
    (keys : List Sig.GTerm) : (refusing M).admits g i u keys = false := by
  rcases hg with rfl | rfl | rfl <;> simp [refusing]

/-- They have the theory's constructions. -/
theorem refusing_same : (loc M).SameConstructions (refusing M) :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

/-- The theory's tests land off its layer outside its symbols. -/
theorem landsOff : (loc M).tests.LandsOff registry.theory (loc M).tests :=
  .self fun g hgd hgT args => (M.normal.roots g hgd hgT args).1

/-- They admit its deconstructions at `exp` and `gmult`. -/
theorem refusing_admitsAt :
    (loc M).AdmitsAt (fun g => g = S.exp ∨ g = S.gmult) (refusing M) where
  toSameConstructions := refusing_same M
  normal _ h := h
  admits {g c r} hg hon hN := by
    have hne : ¬ (g = S.add ∨ g = S.neg ∨ g = S.mult) := by
      have hd := S.distinct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
      rcases hg with rfl | rfl <;> tauto
    simp only [refusing, hne, decide_false, Bool.not_false, Bool.true_and]
    exact (loc M).admits_of_onLayer hon hN

/-- Normal deduction over the refusing tests, which are also the theory's. -/
@[expose] def refusingPlain : Mode registry (refusing M) (refusing M) :=
  Mode.plain M.normal.ok M.normal.split (.refl _) (landsOff M)

/-- What the first pass keeps, over them. -/
@[expose] def refusingKept (hs : ∀ g, (loc M).inT g = true ↔ ModSym S g)
    (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing M)) :
    Mode registry (refusing M) (refusing M) :=
  Mode.kept M.normal.ok M.normal.split (.refl _) (landsOff M) ((loc M).notFollowsOk hs)
    (fun _ hg => M.normal.not_argwise hg) heads fresh hF

/-- What the model has for fresh names, over the refusing tests, where it passes the check of
all of the criteria of its table's parts `Q`. -/
theorem refusingFacts {Q : Theories.TableCriteria.Parts S}
    (full : Theories.TableCriteria.fullB M Q = true) : FreshFacts registry (refusing M) :=
  let F := (⟨Theories.TableCriteria.construction M Q full, fun _ _ _ h => normalApp_of_normal h⟩ :
    DeductionOrder.FreshRequirements registry (refusing M)).facts
  ⟨F.pub, F.ku, F.reachable, F.canonical, F.laws⟩

end Model

/-! ## The case study -/

open Tamalean.Examples.DHModule.Dh Tamalean.Test.Theories.DHModuleDeduction

/-- The case study's theory symbols are the module's, as the kernel decides. -/
theorem caseSyms : ∀ g, (loc registryOverTheory).inT g = true ↔ ModSym theorySymbols g :=
  syms registryOverTheory (by decide +kernel)

/-- What the case study's registry has for fresh names. -/
theorem freshFacts : FreshFacts registry (loc registryOverTheory).tests :=
  let F := (⟨construction, fun _ _ _ h => normalApp_of_normal h⟩ :
    DeductionOrder.FreshRequirements registry (loc registryOverTheory).tests).facts
  ⟨F.pub, F.ku, F.reachable, F.canonical, F.laws⟩

/-- `mult` is commutative in the carrier. -/
theorem multComm : theorySymbols.toRing.mult ∈ registry.theory.commutative := by decide +kernel

/-- Normal deduction builds from public names. -/
theorem plain : (Mode.plain registryOverTheory.normal.ok registryOverTheory.normal.split (.refl _)
    (landsOff registryOverTheory) : Mode registry (loc registryOverTheory).tests
      (loc registryOverTheory).tests).BuildsPublic :=
  Mode.plain_buildsPublic freshFacts

/-- What the first pass keeps builds from public names, with fresh names or without. -/
example (fresh : Bool) (hF : fresh = true → FreshFacts registry (loc registryOverTheory).tests) :
    (Mode.kept registryOverTheory.normal.ok registryOverTheory.normal.split (.refl _)
      (landsOff registryOverTheory) ((loc registryOverTheory).notFollowsOk caseSyms)
      (fun _ hg => registryOverTheory.normal.not_argwise hg) [head] fresh hF :
      Mode registry (loc registryOverTheory).tests (loc registryOverTheory).tests).BuildsPublic :=
  Mode.kept_buildsPublic freshFacts

/-- Under normal deduction, a block makes known a normal form all of whose monomials are
multiplied. -/
example {acc : GDetailedTrace protocolSig} {t : GState protocolSig}
    (hacc : GSteps registry initialState acc t)
    (hnd : normalDeduction (loc registryOverTheory).tests acc)
    {c : protocolSig.GTerm} (hc : registry.theory.normTerm c = c)
    (hm : ∀ e ∈ monomials theorySymbols.toRing c,
      Multiplied registry.theory theorySymbols.toRing t e) :
    ∃ blk t', Extends registry (loc registryOverTheory).tests acc t blk t' ∧ Known t' c :=
  closes_of_multiplied (loc registryOverTheory) fullCarrier.toRing
    (fun f hf => (caseSyms f).2 (.inl hf)) multComm
    (loc registryOverTheory).sameConstructions_tests plain hacc hnd hc hm

/-- Both modes over the refusing tests build from public names. -/
example : (refusingPlain registryOverTheory).BuildsPublic :=
  Mode.plain_buildsPublic (refusingFacts registryOverTheory registryTheoryCriteriaFull)

example (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing registryOverTheory)) :
    (refusingKept registryOverTheory caseSyms [head] fresh hF).BuildsPublic :=
  Mode.kept_buildsPublic (refusingFacts registryOverTheory registryTheoryCriteriaFull)

/--
info: 'Tamalean.Metatheory.Theories.DHModule.closes_of_multiplied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closes_of_multiplied

end Tamalean.Test.Theories.DHModuleClosureBuilt
