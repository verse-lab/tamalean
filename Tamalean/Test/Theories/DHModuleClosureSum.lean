module

public import Tamalean.Metatheory.Theories.DHModule.ClosureSum
public import Tamalean.Test.Theories.DHModuleClosureBuilt
public import Tamalean.Test.Theories.DHModuleSumInvariant

/-!
# The closures at `add`, `neg` and `mult` from the sum invariant, on models

`DHModule.builtCloses` at a model whose theory's symbols are the module's, which passes the check
of all of the criteria of its table's parts and the sum restriction, over the theory's tests with
every deconstruction at `add`, `neg` and `mult` refused
(`DHModuleClosureBuilt.refusing`): under normal deduction and under what the first pass keeps,
with fresh names or without.  The closures at `exp` and `gmult` hold there too, from those at `add`
and `mult` (`powers`).  They are instantiated at the additive Diffie–Hellman example and at
`Given`, whose rule `Add` sums two terms it receives, from the models' checks alone.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleClosureSum

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.DHModule
  Tamalean.Metatheory.Theories.DHModule Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.DeductionOrder (FreshFacts)
open DHModuleClosureBuilt (loc syms refusing refusing_same refusing_admitsAt refusingPlain
  refusingKept refusingFacts)

/-! ## At a model -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
  (M : Theories.OverTheory Spec.Theories.DHModule.theory registry S)
  (hsyms : ∀ g, (loc M).inT g = true ↔ ModSym S g) {Q : Theories.TableCriteria.Parts S}
  (full : Theories.TableCriteria.fullB M Q = true) (hs : sumRestrictedB S registry = true)

include hsyms full hs in
/-- **Normal deduction over the refusing tests has the closures at `add`, `neg` and `mult`.** -/
theorem plain {g : Sig.FunSym} (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) :
    (refusingPlain M).ClosesAt g :=
  builtCloses_plain (.ofModel M full hs) (loc M) (fun f hf => (hsyms f).2 (.inl hf))
    (refusing_same M) (refusingFacts M full) hg

include full hs in
/-- **So does what the first pass keeps, over them**, with fresh names or without. -/
theorem kept (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing M)) {g : Sig.FunSym}
    (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) :
    (refusingKept M hsyms heads fresh hF).ClosesAt g :=
  builtCloses_kept (.ofModel M full hs) (loc M) (fun f hf => (hsyms f).2 (.inl hf))
    (refusing_same M) (refusingFacts M full) hg

include hsyms in
/-- **The closures at `exp` and `gmult` over the refusing tests**, under any mode with those at
`add` and `mult`. -/
theorem powers {D : TheoryDeduction Sig} {N : Mode registry D (refusing M)}
    (hadd : N.ClosesAt S.add) (hmult : N.ClosesAt S.mult) {g : Sig.FunSym}
    (hg : g = S.exp ∨ g = S.gmult) : N.ClosesAt g := by
  have hgrp : (loc M).inT S.exp = true ∧ (loc M).inT S.neutral = true ∧
      (loc M).inT S.gmult = true :=
    ⟨(hsyms _).2 (.inr (.inl rfl)), (hsyms _).2 (.inr (.inr (.inl rfl))),
      (hsyms _).2 (.inr (.inr (.inr rfl)))⟩
  have hns := fun p hp => (notFollows_start S p hp).2.2
  intro acc t args hacc hnd honce hlen hargs
  rcases hg with rfl | rfl
  · exact DeductionLocal.expCloses _ (.of_carrier M.carrier) (fun f hf => (hsyms f).2 (.inl hf))
      hgrp (refusing_admitsAt M) hns hadd hmult hacc hnd honce hlen hargs
  · exact DeductionLocal.gmultCloses _ (.of_carrier M.carrier) (fun f hf => (hsyms f).2 (.inl hf))
      hgrp (refusing_admitsAt M) hns hadd hmult hacc hnd honce hlen hargs

include hsyms full hs in
/-- Normal deduction over the refusing tests has them. -/
theorem plain_powers {g : Sig.FunSym} (hg : g = S.exp ∨ g = S.gmult) :
    (refusingPlain M).ClosesAt g :=
  powers M hsyms (plain M hsyms full hs (.inl rfl)) (plain M hsyms full hs (.inr (.inr rfl))) hg

include full hs in
/-- So does what the first pass keeps. -/
theorem kept_powers (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing M)) {g : Sig.FunSym}
    (hg : g = S.exp ∨ g = S.gmult) : (refusingKept M hsyms heads fresh hF).ClosesAt g :=
  powers M hsyms (kept M hsyms full hs heads fresh hF (.inl rfl))
    (kept M hsyms full hs heads fresh hF (.inr (.inr rfl))) hg

end Model

/-! ## The additive Diffie–Hellman example -/

namespace Dh

open Tamalean.Examples.DHModule.Dh

example {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (refusingPlain registryOverTheory).ClosesAt g :=
  plain registryOverTheory (syms registryOverTheory (by decide +kernel)) registryTheoryCriteriaFull
    DHModuleSumInvariant.Dh.passes hg

example (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing registryOverTheory))
    {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (refusingKept registryOverTheory (syms registryOverTheory (by decide +kernel)) heads fresh
      hF).ClosesAt g :=
  kept registryOverTheory (syms registryOverTheory (by decide +kernel)) registryTheoryCriteriaFull
    DHModuleSumInvariant.Dh.passes heads fresh hF hg

end Dh

/-! ## `Given`, whose rule sums what it receives -/

namespace Given

open DHModuleSumRestricted.Given

example {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (refusingPlain registryOverTheory).ClosesAt g :=
  plain registryOverTheory (syms registryOverTheory (by decide +kernel)) registryTheoryCriteriaFull
    DHModuleSumInvariant.Given.passes hg

example (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing registryOverTheory))
    {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (refusingKept registryOverTheory (syms registryOverTheory (by decide +kernel)) heads fresh
      hF).ClosesAt g :=
  kept registryOverTheory (syms registryOverTheory (by decide +kernel)) registryTheoryCriteriaFull
    DHModuleSumInvariant.Given.passes heads fresh hF hg

end Given

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Theories.DHModule.builtCloses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms builtCloses

end Tamalean.Test.Theories.DHModuleClosureSum
