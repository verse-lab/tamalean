module

public import Tamalean.Metatheory.Theories.DHGroup.DeductionPatterns
public import Tamalean.Metatheory.Proof.Checker.RedundancyDeductionSimulation

/-!
# Normal deduction under Diffie–Hellman: the elimination

For a registry over the DH group with the requirements (`DeductionRequirements`), every valid
trace has a counterpart that meets the criterion of normal deduction under Diffie–Hellman
(`normalDeduction (deduction S inT)`, `Deduction.lean`), with the same labels apart from `KU`
actions:

* its constructions at `exp`, `mult` and `inv` are in normal form (Tamarin's N1), at `mult` up to
  the arrangement of the factors, which the normalizer sorts;
* its deconstructions at theory symbols are `d_exp_0` of an exponentiation and `d_inv_0` of an
  inverse: none at the exponent, none of a product (the rules Tamarin has variants for);
* no `d_exp_0` reads the `KD` that another concluded (Tamarin's `forbiddenEdge` for `d_exp`).

`eliminate` computes the counterpart: the generic simulation of the attacker
(`NormalDeduction.eliminateWith`, `RedundancyDeductionSimulation.lean`) with the closure of the
known terms under the DH group's symbols (`closureBlock`, `DeductionClosure.lean`).  As a
function it is defined for every registry over the five symbols (`eliminateDH`), and the kernel
evaluates it; the theorems hold for the registries with the requirements, which the kernel
decides but for the laws of the carrier, proved once.

The requirements, and how each is decided for a model:

* `normal`: normal construction's requirements (`NormalConstruction.Requirements`), which every
  model over Diffie–Hellman has: the registry's shape, `coerce`, fresh names from `fr`, a
  deconstruction rule at every argument of a theory symbol (the kernel, by `decide`), and the
  carrier's layer laws (theorems of the DH group, lifted through the model's destructor and
  ground equations);
* `factors`: the multiplication restriction on every rule (`multRestrictedB`, the kernel) and
  the carrier's accessible-factor law (`FactorCarrier.withDestructors`);
* `symbols`: the theory symbols are the five of the DH group, with their arities (the kernel);
* `readers`: every rule that reads `KD` is `coerce`, a deconstruction rule
  of a theory symbol, or a destruction whose walk down its carrier is closed
  (`NormalDeduction.walkOk`, the kernel): the symbols on the way to the conclusion's term are
  argument-wise, and the registry has the deconstruction rule of every level.  The rules the
  frontend derives from a model's equations are of that kind, deeper right-hand sides
  included.

The frontend emits these requirements for a model over `diffie-hellman`
(`{registry}NormalDeduction`), and such a model's redundancy criteria are those with normal
deduction (`Builtin.deductionCriteria` at `requirements`), whose forbidden patterns run the
tests of `DeductionPatterns.lean`, with deconstruction before construction on top
(`DeductionOrder.lean`).  A model that fails a check keeps the criteria without it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The elimination of normal deduction under Diffie–Hellman, as a function**: for the theory
symbols `inT`, the generic simulation with the DH group's closure.  Defined for every registry
over the five symbols. -/
def eliminateDH (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
    (K : Constructors S) (inT : Sig.FunSym → Bool) (dt : GDetailedTrace Sig) :
    GDetailedTrace Sig :=
  NormalDeduction.eliminateWith registry inT [] (closureBlock registry K) dt

namespace DeductionRequirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature}
  (C : DeductionRequirements registry S)

/-- **The requirements of the criterion's elimination**, from those of a registry over the DH
group. -/
def requirements : NormalDeduction.Requirements registry where
  deduction := C.tests
  split := C.normal.split
  ok := C.normal.ok
  layer := C.normal.layer
  roots := C.normal.roots
  readers := NormalDeduction.readerOrUnionB_nil C.readers
  notFollows := by simp [deduction, TheoryDeduction.notItself, C.ok.exp, C.ok.arity_exp]
  onLayer := onLayer_of_normalApp C.dh C.ok
  closure := C.closure
  commutative _ _ _ _ _ := by simp [deduction, admits]
  patterns := C.patterns
  irreducibleAt := [S.exp, S.inv]
  irreducibleAt_sound g hg := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨C.ok.exp, fun args hlen hargs hn => ?_⟩
      rw [C.ok.arity_exp] at hlen
      match args, hlen with
      | [b, x], _ =>
          have hn' : expNormal S b x = true := by
            simpa [deduction, normalApp, S.exp_ne_mult] using hn
          exact C.dh.normal_exp (hargs b (by simp)) (hargs x (by simp)) hn'
    · refine ⟨C.ok.inv, fun args hlen hargs hn => ?_⟩
      rw [C.ok.arity_inv] at hlen
      match args, hlen with
      | [a], _ =>
          have hn' : invNormal S a = true := by simpa [deduction, normalApp] using hn
          rw [C.dh.inv_normal (hargs a (by simp)), C.dh.normal_inv (hargs a (by simp)) hn']
  irreducibleACAt := [S.mult]
  irreducibleACAt_sound g hg := by
    rw [List.mem_singleton] at hg
    subst hg
    refine ⟨C.ok.mult, fun args hlen hargs hn => ?_⟩
    rw [C.ok.arity_mult] at hlen
    match args, hlen with
    | [a, b], _ =>
        have hn' : multNormal S a b = true := by simpa [deduction, normalApp] using hn
        exact C.dh.normal_mult_acCanon C.factors.carrier.acCanon (hargs a (by simp))
          (hargs b (by simp)) hn'

/-- **The elimination**: the counterpart of a trace that meets the criterion. -/
def eliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  eliminateDH registry C.constructors C.normal.inT dt

theorem eliminate_eq (dt : GDetailedTrace Sig) : C.eliminate dt =
    NormalDeduction.eliminateWith registry C.requirements.deduction.inT C.requirements.unions
      (closureBlock registry C.constructors) dt := rfl

variable {dt : GDetailedTrace Sig}

/-- **The elimination keeps a trace valid.** -/
theorem eliminate_valid (hv : registry.ValidTrace dt) : registry.ValidTrace (C.eliminate dt) :=
  NormalDeduction.eliminateWith_valid C.requirements C.closureBlock_spec hv

/-- **The elimination's result meets the criterion**: normal constructions, deconstructions of
exponentiations at the base and of inverses only, and no exponentiation after another. -/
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

/-- **The criterion implies normal construction's**: a normal construction at a symbol of the
DH group concludes an application of one. -/
theorem normalConstruction_of_normalDeduction (htr : registry.DetailedTraces dt)
    (h : normalDeduction C.tests dt) : normalConstructionCriterion C.normal.inT dt :=
  C.requirements.normalConstruction_of_normalDeduction htr h

end DeductionRequirements

end Tamalean.Metatheory.Theories.DHGroup
