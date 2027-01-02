module

public import Tamalean.Metatheory.Theories.DHModule.ClosureSum
public import Tamalean.Test.Theories.DHModuleClosureBuilt
public import Tamalean.Test.Theories.DHModuleSumInvariant

/-!
# The closures at `add`, `neg` and `mult` from the sum invariant, on models

`DHModule.builtCloses` at a model that passes the module's check, fresh names' check and the sum
restriction, over the criteria's tests with every deconstruction at `add`, `neg` and `mult` refused
(`DHModuleClosureBuilt.refusing`): under normal deduction and under what the first pass keeps,
with fresh names or without.  It is instantiated at the additive Diffie–Hellman example and at
`Given`, whose rule `Add` sums two terms it receives, from the models' checks alone.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHModuleClosureSum

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.DHModule
  Tamalean.Metatheory.Theories.DHModule Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.DeductionOrder (FreshFacts)
open DHModuleClosureBuilt (refusing refusing_same ringSyms refusingFacts)

/-! ## At a model -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
  {M : Theories.OverTheory Spec.Theories.DHModule.theory registry S} (ok : okB M = true)
  (full : fullB M = true) (hs : sumRestrictedB S registry = true)

include full hs in
/-- **Normal deduction over the refusing tests has the closures at `add`, `neg` and `mult`.** -/
theorem plain {g : Sig.FunSym} (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) :
    (Mode.plain (D := refusing ok) M.normal rfl).ClosesAt g :=
  builtCloses_plain (.ofModel M full hs) (requirements ok) (ringSyms ok) (refusing_same ok)
    (refusingFacts ok full) hg

include full hs in
/-- **So does what the first pass keeps, over them**, with fresh names or without. -/
theorem kept (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing ok)) {g : Sig.FunSym}
    (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) :
    (Mode.kept (D := refusing ok) M.normal rfl (requirements ok).notFollowsOk heads fresh
      hF).ClosesAt g :=
  builtCloses_kept (.ofModel M full hs) (requirements ok) (ringSyms ok) (refusing_same ok)
    (refusingFacts ok full) hg

end Model

/-! ## The additive Diffie–Hellman example -/

namespace Dh

open Tamalean.Examples.DHModule.Dh

example {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (Mode.plain (D := refusing registryTheoryCriteriaOk) registryOverTheory.normal
      rfl).ClosesAt g :=
  plain registryTheoryCriteriaOk registryTheoryCriteriaFull DHModuleSumInvariant.Dh.passes hg

example (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing registryTheoryCriteriaOk))
    {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (Mode.kept (D := refusing registryTheoryCriteriaOk) registryOverTheory.normal rfl
      (requirements registryTheoryCriteriaOk).notFollowsOk heads fresh hF).ClosesAt g :=
  kept registryTheoryCriteriaOk registryTheoryCriteriaFull DHModuleSumInvariant.Dh.passes
    heads fresh hF hg

end Dh

/-! ## `Given`, whose rule sums what it receives -/

namespace Given

open DHModuleSumRestricted.Given

example {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (Mode.plain (D := refusing registryTheoryCriteriaOk) registryOverTheory.normal
      rfl).ClosesAt g :=
  plain registryTheoryCriteriaOk registryTheoryCriteriaFull DHModuleSumInvariant.Given.passes hg

example (heads : List (TransparentHead registry)) (fresh : Bool)
    (hF : fresh = true → FreshFacts registry (refusing registryTheoryCriteriaOk))
    {g : protocolSig.FunSym}
    (hg : g = theorySymbols.add ∨ g = theorySymbols.neg ∨ g = theorySymbols.mult) :
    (Mode.kept (D := refusing registryTheoryCriteriaOk) registryOverTheory.normal rfl
      (requirements registryTheoryCriteriaOk).notFollowsOk heads fresh hF).ClosesAt g :=
  kept registryTheoryCriteriaOk registryTheoryCriteriaFull DHModuleSumInvariant.Given.passes
    heads fresh hF hg

end Given

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Theories.DHModule.builtCloses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms builtCloses

end Tamalean.Test.Theories.DHModuleClosureSum
