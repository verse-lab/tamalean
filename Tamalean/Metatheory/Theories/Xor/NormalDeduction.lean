module

public import Tamalean.Metatheory.Theories.Xor.DeductionPatterns
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionSimulation

/-!
# Normal deduction under xor: the elimination

For a registry over xor with the requirements (`DeductionRequirements`), every valid trace has
a counterpart that meets the criterion of normal deduction under xor
(`normalDeduction (deduction xr zr inT)`, `Deduction.lean`), with the same labels apart from `KU`
actions:

* its constructions at `⊕` are in normal form (Tamarin's N1) up to the arrangement of the
  summands: neither argument is `zero`, and they share no summand;
* its deconstructions at theory symbols are `d_xor_0` steps whose key shares a summand with the
  received sum, which keeps one: Tamarin's two xor deconstruction rules, instantiated in normal
  form; none at the second argument;
* no `d_xor_0` reads the `KD` that another concluded (Tamarin's `forbiddenEdge` for `d_xor`).

`eliminate` computes the counterpart: the generic simulation of the attacker
(`NormalDeduction.eliminateWith`, `RedundancyDeductionSimulation.lean`) with the closure of the
known terms under `⊕` (`closureBlock`, `DeductionClosure.lean`).  As a function it is defined for
every registry over the two symbols (`eliminateXor`), and the kernel evaluates it; the theorems
hold for the registries with the requirements, which the kernel decides but for the laws of the
carrier, proved once.

The requirements, and how each is decided for a model:

* `normal`: normal construction's requirements (`NormalConstruction.Requirements`), which every
  model over xor has;
* `carrier`: the carrier's bag law, its normal forms are xor-canonical, and its AC
  canonicalization is the AC engine at a spec that declares `⊕` (`CancelCarrier`), proved for xor
  with any layer of the model's equations, its ground ones among them
  (`deductionCarrier_withDestructors`);
* `symbols`: the theory symbols are `⊕` and `zero`, with their arities (the kernel);
* `readers`: every rule that reads `KD` is `coerce`, a deconstruction rule
  of a theory symbol, or a destruction whose walk down its carrier is closed
  (`NormalDeduction.walkOk`, the kernel).

There is no restriction on the protocol's rules: the closure reads none (CSF'18's Theorem 1
holds for all protocol rules).  The frontend emits these requirements for a model over `xor`
without ground equations (`{registry}NormalDeduction`), and such a model's redundancy criteria
are those with normal deduction (`Builtin.deductionCriteria` at `requirements`), whose
forbidden patterns run the tests of `DeductionPatterns.lean`.  A model that fails a check keeps
the criteria without it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The elimination of normal deduction under xor, as a function**: for the theory symbols
`inT`, the generic simulation with xor's closure.  Defined for every registry over the two
symbols. -/
def eliminateXor (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {xr zr : Sig.FunSym} (K : Constructors xr zr)
    (inT : Sig.FunSym → Bool) (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  NormalDeduction.eliminateWith registry inT (closureBlock registry K) dt

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {xr zr : Sig.FunSym}
  (C : DeductionRequirements registry xr zr)

/-- **The requirements of the criterion's elimination**, from those of a registry over xor.  A
construction at `⊕` on the traces the criterion keeps is its own normal form up to the
arrangement of its summands (`irreducibleACAt`, `CancelCarrier.normal_xor_acCanon`). -/
def requirements : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := C.readers
  notFollows := by simp [deduction, TheoryDeduction.notItself, C.ok.xor, C.ok.arity_xor]
  onLayer := onLayer_of_normalApp C.carrier C.ok
  closure := C.closure
  commutative _ _ _ _ _ := by simp [deduction, admits]
  patterns := C.patterns
  irreducibleACAt := [xr]
  irreducibleACAt_sound g hg := by
    rw [List.mem_singleton] at hg
    subst g
    refine ⟨C.ok.xor, fun args hlen hargs hn => ?_⟩
    rw [C.ok.arity_xor] at hlen
    match args, hlen with
    | [a, b], _ =>
        have hn' : xorNormal xr zr a b = true := by simpa [deduction, normalApp] using hn
        exact C.carrier.normal_xor_acCanon (hargs a (by simp)) (hargs b (by simp)) hn'

/-- **The elimination**: the counterpart of a trace that meets the criterion. -/
def eliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  eliminateXor registry C.constructors C.normal.inT dt

theorem eliminate_eq (dt : GDetailedTrace Sig) : C.eliminate dt =
    NormalDeduction.eliminateWith registry C.requirements.deduction.inT
      (closureBlock registry C.constructors) dt := rfl

variable {dt : GDetailedTrace Sig}

/-- **The elimination keeps a trace valid.** -/
theorem eliminate_valid (hv : registry.ValidTrace dt) : registry.ValidTrace (C.eliminate dt) :=
  NormalDeduction.eliminateWith_valid C.requirements C.closureBlock_spec hv

/-- **The elimination's result meets the criterion**: normal constructions at `⊕`, admitted
deconstructions at its first argument only, and no xor deconstruction after another. -/
theorem eliminate_criterion (hv : registry.ValidTrace dt) :
    normalDeduction C.tests (C.eliminate dt) :=
  NormalDeduction.eliminateWith_criterion C.requirements C.closureBlock_spec hv.1

/-- **The elimination keeps the labels** that are no `KU` actions, in order. -/
theorem kuFreeLabels_eliminate (hv : registry.ValidTrace dt) :
    (C.eliminate dt).kuFreeLabels = dt.kuFreeLabels :=
  NormalDeduction.kuFreeLabels_eliminateWith C.requirements C.closureBlock_spec hv.1

/-- The elimination's result derives no `KU` and no `KD` fact twice. -/
theorem eliminate_derivedOnce (hv : registry.ValidTrace dt) : DerivedOnce (C.eliminate dt) :=
  NormalDeduction.eliminateWith_derivedOnce C.requirements C.closureBlock_spec hv.1

/-- **The criterion implies normal construction's**: a normal construction at a symbol of xor
concludes a sum or `zero`. -/
theorem normalConstruction_of_normalDeduction (htr : registry.DetailedTraces dt)
    (h : normalDeduction C.tests dt) : normalConstructionCriterion C.normal.inT dt :=
  C.requirements.normalConstruction_of_normalDeduction htr h

end DeductionRequirements

end Tamalean.Metatheory.Theories.Xor
