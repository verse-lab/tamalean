module

public import Tamalean.Metatheory.Theories.DHModule.ClosureBuilt
public import Tamalean.Test.Theories.DHModuleDeduction
import all Tamalean.Test.Theories.DHModuleDeduction

/-!
# Multiplied normal forms made known, on additive Diffie–Hellman's case study

Both modes build from public names at the case study's registry (`Mode.BuildsPublic`), over the
criteria's tests and over tests that refuse the deconstructions at `add`, `neg` and `mult`.  So
under each, a block makes known a normal form all of whose monomials are multiplied
(`DHModule.closes_of_multiplied`); over the refusing tests, that gives the closure at a symbol.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleClosureBuilt

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.DHModule
  Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Examples.DHModule.Dh Tamalean.Test.Theories.DHModuleDeduction

/-- What the case study's registry has for fresh names. -/
theorem freshFacts : DeductionOrder.FreshFacts registry requirements.tests :=
  (requirements.fresh construction).facts

/-- The ring's symbols are the theory's. -/
theorem ringSyms (f : protocolSig.FunSym)
    (h : Theories.NormalForm.RingSym theorySymbols.toRing f) :
    requirements.normal.inT f = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- `mult` is commutative in the carrier. -/
theorem multComm : theorySymbols.toRing.mult ∈ registry.theory.commutative := by decide +kernel

/-- Normal deduction builds from public names. -/
theorem plain : (Mode.plain (D := requirements.tests) requirements.normal rfl).BuildsPublic :=
  Mode.plain_buildsPublic freshFacts

/-- What the first pass keeps builds from public names, with fresh names or without. -/
example (fresh : Bool)
    (hF : fresh = true → DeductionOrder.FreshFacts registry requirements.tests) :
    (requirements.kept [head] fresh hF).BuildsPublic :=
  Mode.kept_buildsPublic freshFacts

/-- Under normal deduction, a block makes known a normal form all of whose monomials are
multiplied. -/
example {acc : GDetailedTrace protocolSig} {t : GState protocolSig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction requirements.tests acc)
    {c : protocolSig.GTerm} (hc : registry.theory.normTerm c = c)
    (hm : ∀ e ∈ monomials theorySymbols.toRing c,
      Multiplied registry.theory theorySymbols.toRing t e) :
    ∃ blk t', Extends registry requirements.tests acc t blk t' ∧ Known t' c :=
  closes_of_multiplied requirements ringCarrier.ring ringSyms multComm
    requirements.sameConstructions_tests plain hacc hnd hc hm

/-! ## Tests that refuse the deconstructions at `add`, `neg` and `mult` -/

/-- The criteria's tests, refusing every deconstruction at `add`, `neg` and `mult`. -/
def refusing : TheoryDeduction protocolSig :=
  { requirements.tests with
    admits := fun g i u keys =>
      !decide (g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) &&
        requirements.tests.admits g i u keys }

example (u : protocolSig.GTerm) (keys : List protocolSig.GTerm) :
    refusing.admits theorySymbols.add 0 u keys = false := by
  simp [refusing]

/-- They have the criteria's constructions. -/
theorem refusing_same : requirements.SameConstructions refusing :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

/-- What the case study's registry has for fresh names, over them. -/
theorem refusingFacts : DeductionOrder.FreshFacts registry refusing :=
  ⟨freshFacts.pub, freshFacts.ku, freshFacts.reachable, freshFacts.canonical, freshFacts.laws⟩

/-- Both modes over them build from public names. -/
example : (Mode.plain (D := refusing) requirements.normal rfl).BuildsPublic :=
  Mode.plain_buildsPublic refusingFacts

example (fresh : Bool) (hF : fresh = true → DeductionOrder.FreshFacts registry refusing) :
    (Mode.kept (D := refusing) requirements.normal rfl requirements.notFollowsOk [head] fresh
      hF).BuildsPublic :=
  Mode.kept_buildsPublic refusingFacts

/-- Under a mode over them that builds from public names, the closure at a symbol follows from
the multiplied monomials of the normal forms it asks for. -/
example {M : Mode registry refusing} (hpub : M.BuildsPublic) {g : protocolSig.FunSym}
    (hm : ∀ {acc : GDetailedTrace protocolSig} {t : GState protocolSig}
      {args : List protocolSig.GTerm}, GSteps registry initialState acc t → M.Inv acc →
      (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) →
      ∀ e ∈ monomials theorySymbols.toRing (registry.theory.normTerm (.func g args)),
        Multiplied registry.theory theorySymbols.toRing t e) :
    M.ClosesAt g := fun hacc hnd _ _ hargs =>
  closes_of_multiplied requirements ringCarrier.ring ringSyms multComm refusing_same hpub hacc hnd
    (registry.theory.normTerm_idempotent _) (hm hacc hnd hargs)

/--
info: 'Tamalean.Metatheory.Theories.DHModule.closes_of_multiplied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closes_of_multiplied

end Tamalean.Test.Theories.DHModuleClosureBuilt
