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
that passes the module's check, so that the test of the closures from the sum invariant uses them
too.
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
  {M : Theories.OverTheory Spec.Theories.DHModule.theory registry S} (ok : okB M = true)

/-- The criteria's tests at the model, refusing every deconstruction at `add`, `neg` and `mult`. -/
@[expose] def refusing : TheoryDeduction Sig :=
  { (requirements ok).tests with
    admits := fun g i u keys => !decide (g = S.add ∨ g = S.neg ∨ g = S.mult) &&
      (requirements ok).tests.admits g i u keys }

example {g : Sig.FunSym} (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) (i : Nat) (u : Sig.GTerm)
    (keys : List Sig.GTerm) : (refusing ok).admits g i u keys = false := by
  rcases hg with rfl | rfl | rfl <;> simp [refusing]

/-- They have the criteria's constructions. -/
theorem refusing_same : (requirements ok).toLocal.SameConstructions (refusing ok) :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

/-- They admit its deconstructions at `exp` and `gmult`. -/
theorem refusing_admitsAt :
    (requirements ok).toLocal.AdmitsAt (fun g => g = S.exp ∨ g = S.gmult) (refusing ok) where
  toSameConstructions := refusing_same ok
  normal _ h := h
  admits {g c r} hg hon hN := by
    have hne : ¬ (g = S.add ∨ g = S.neg ∨ g = S.mult) := by
      have hd := S.distinct
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
      rcases hg with rfl | rfl <;> tauto
    simp only [refusing, hne, decide_false, Bool.not_false, Bool.true_and]
    exact (requirements ok).toLocal.admits_of_onLayer hon hN

/-- Normal deduction over the refusing tests, which are also the theory's. -/
@[expose] def refusingPlain : Mode registry (refusing ok) (refusing ok) :=
  Mode.plain M.normal.ok M.normal.split (.refl _) (requirements ok).landsOff

/-- What the first pass keeps, over them. -/
@[expose] def refusingKept (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing ok)) :
    Mode registry (refusing ok) (refusing ok) :=
  Mode.kept M.normal.ok M.normal.split (.refl _) (requirements ok).landsOff
    (requirements ok).notFollowsOk (fun _ hg => M.normal.not_argwise hg) heads fresh hF

/-- The module's symbols are the criteria's, by its check. -/
theorem modSyms (f : Sig.FunSym) (hf : ModSym S f) : (requirements ok).toLocal.inT f = true :=
  ((requirements ok).inT_iff (by simp only [okB, Bool.and_eq_true] at ok; exact ok.2) f).2 hf

/-- The ring's are among them. -/
theorem ringSyms (f : Sig.FunSym) (hf : RingSym S.toRing f) :
    (requirements ok).toLocal.inT f = true :=
  modSyms ok f (.inl hf)

/-- What the model has for fresh names, over the refusing tests. -/
theorem refusingFacts (full : fullB M = true) : FreshFacts registry (refusing ok) :=
  let F := ((requirements ok).fresh (construction full)).facts
  ⟨F.pub, F.ku, F.reachable, F.canonical, F.laws⟩

end Model

/-! ## The case study -/

open Tamalean.Examples.DHModule.Dh Tamalean.Test.Theories.DHModuleDeduction

/-- What the case study's registry has for fresh names. -/
theorem freshFacts : FreshFacts registry requirements.tests :=
  (requirements.fresh construction).facts

/-- `mult` is commutative in the carrier. -/
theorem multComm : theorySymbols.toRing.mult ∈ registry.theory.commutative := by decide +kernel

/-- Normal deduction builds from public names. -/
theorem plain : (Mode.plain requirements.normal.ok requirements.normal.split (.refl _)
    requirements.landsOff : Mode registry requirements.tests requirements.tests).BuildsPublic :=
  Mode.plain_buildsPublic freshFacts

/-- What the first pass keeps builds from public names, with fresh names or without. -/
example (fresh : Bool) (hF : fresh = true → FreshFacts registry requirements.tests) :
    (Mode.kept requirements.normal.ok requirements.normal.split (.refl _) requirements.landsOff
      requirements.notFollowsOk (fun _ hg => requirements.normal.not_argwise hg) [head] fresh hF :
      Mode registry requirements.tests requirements.tests).BuildsPublic :=
  Mode.kept_buildsPublic freshFacts

/-- Under normal deduction, a block makes known a normal form all of whose monomials are
multiplied. -/
example {acc : GDetailedTrace protocolSig} {t : GState protocolSig}
    (hacc : GSteps registry initialState acc t) (hnd : normalDeduction requirements.tests acc)
    {c : protocolSig.GTerm} (hc : registry.theory.normTerm c = c)
    (hm : ∀ e ∈ monomials theorySymbols.toRing c,
      Multiplied registry.theory theorySymbols.toRing t e) :
    ∃ blk t', Extends registry requirements.tests acc t blk t' ∧ Known t' c :=
  closes_of_multiplied requirements.toLocal fullCarrier.toRing
    (ringSyms registryTheoryCriteriaOk) multComm requirements.toLocal.sameConstructions_tests plain
    hacc hnd hc hm

/-- Both modes over the refusing tests build from public names. -/
example : (refusingPlain registryTheoryCriteriaOk).BuildsPublic :=
  Mode.plain_buildsPublic (refusingFacts registryTheoryCriteriaOk registryTheoryCriteriaFull)

example (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing registryTheoryCriteriaOk)) :
    (refusingKept registryTheoryCriteriaOk [head] fresh hF).BuildsPublic :=
  Mode.kept_buildsPublic (refusingFacts registryTheoryCriteriaOk registryTheoryCriteriaFull)

/--
info: 'Tamalean.Metatheory.Theories.DHModule.closes_of_multiplied' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms closes_of_multiplied

end Tamalean.Test.Theories.DHModuleClosureBuilt
