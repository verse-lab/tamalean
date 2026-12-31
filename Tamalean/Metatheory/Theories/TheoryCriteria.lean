module

public import Tamalean.Metatheory.Theories.NormalizedEquationalTheory
public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden

/-!
# The criteria a theory enables

Every model gets the one set of built-in criteria (`Builtin.criteria`): normal construction,
normal deduction, pairing, the merges, the commutative criterion, and deconstruction before
construction with fresh names.  Pairing, the merges and the commutative criterion are the model's;
the others hold at a model only where its theory gives their requirements.  A theory states the
criteria it enables with a proof for each (`TheoryCriteria`): at any model the frontend makes over
it (`OverTheory`) that passes the theory's check, which the kernel decides at the model, the
requirements of normal deduction with deconstruction before construction and those of fresh names
(`Enabled`).  The model's criteria, their evidence and its certificate are then the built-in ones
(`TheoryCriteria.criteria`), with nothing proved per model.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories
open Tamalean.Metatheory Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A model over a theory, as the frontend makes it**: its carrier is the theory's rewrite theory
with the layer of the model's equations on it, with normal construction's requirements and the
merges' facts. -/
structure OverTheory {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) where
  layer : DestructorRules Sig.toGTermSignature
  disjoint : layer.DisjointFrom (NormalizedEquationalTheory.rtheory S)
  carrier : registry.theory = NormalizedEquationalTheory.carrier S layer disjoint
  normal : NormalConstruction.Requirements registry
  merges : MergeFacts registry

/-- **The criteria a theory enables at a model**, each with its proof: normal deduction with
deconstruction before construction (`order`), and fresh names (`fresh`).  Normal deduction's
requirements say at which symbols an admitted deconstruction rewrites (`rewrites`), where the
criteria close a deconstruction that concludes its own application. -/
structure Enabled (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) where
  order : DeductionOrder.Requirements registry heads
  fresh : DeductionOrder.FreshRequirements registry order.deduction.deduction

/-- **The criteria a theory enables**, with a proof for each: at a model over the theory `T` that
passes its check (`okB`), the requirements of the built-in criteria (`enabled`). -/
class TheoryCriteria (T : Theory) {Symbols : outParam (GTermSignature → Type)}
    [NormalizedEquationalTheory Symbols] [TheoryImpl T Symbols] where
  /-- what the criteria ask of the model, decided by the kernel there -/
  okB {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature} : OverTheory registry S → Bool
  /-- the requirements of the criteria it enables there -/
  enabled {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
    (M : OverTheory registry S) : okB M = true → (heads : List (TransparentHead registry)) →
      Enabled registry heads

namespace TheoryCriteria

variable {T : Theory} {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]
  [TheoryImpl T Symbols] [TheoryCriteria T] {registry : GRuleRegistry Sig}
  [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature} (M : OverTheory registry S)
  (h : okB (T := T) M = true) (heads : List (TransparentHead registry))

/-- **The model's criteria**: the built-in ones, from the requirements the theory gives. -/
def criteria : RedundancyCriteria registry :=
  Builtin.criteria registry heads (enabled (T := T) M h heads).order
    (enabled (T := T) M h heads).fresh

/-- The checker's evidence for them. -/
@[instance_reducible]
def evidence : Refutation.Checker.ReductionEvidence (criteria (T := T) M h heads) :=
  Builtin.evidence registry heads M.merges (enabled (T := T) M h heads).order
    (enabled (T := T) M h heads).fresh

theorem evidence_sound :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _ (criteria (T := T) M h heads)
      (evidence (T := T) M h heads) :=
  Builtin.evidence_sound registry heads M.merges _ _

end TheoryCriteria

end Tamalean.Metatheory.Theories
