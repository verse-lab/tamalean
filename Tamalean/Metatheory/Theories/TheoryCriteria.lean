module

public import Tamalean.Metatheory.Theories.NormalizedEquationalTheory
public import Tamalean.Metatheory.Proof.Checker.RedundancyForbidden
public import Tamalean.Metatheory.Proof.Checker.RedundancyOneElementOut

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
from those requirements (`Builtin.criteria`), with nothing proved per model.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories
open Tamalean.Metatheory Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A model over the theory `T`, as the frontend makes it**: `T`'s symbols in the model's
signature (`embedding`, at which `T`'s symbols are `S`), and a carrier that is `T`'s rewrite theory
with the layer of the model's equations on it, with normal construction's requirements and the
merges' facts. -/
structure OverTheory (T : Theory) {Symbols : GTermSignature → Type}
    [NormalizedEquationalTheory Symbols] [TheoryImpl T Symbols]
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) where
  embedding : SigMap (Decl.sig T.decls FASig.none) Sig
  symbols : TheoryImpl.symbolsIn (T := T) embedding = S
  layer : DestructorRules Sig.toGTermSignature
  disjoint : layer.DisjointFrom (NormalizedEquationalTheory.rtheory S)
  carrier : registry.theory = NormalizedEquationalTheory.carrier S layer disjoint
  normal : NormalConstruction.Requirements registry
  merges : MergeFacts registry

/-- **The criteria a theory enables at a model**, each with its proof: all of the built-in
criteria, from normal deduction with deconstruction before construction (`order`) and fresh names
(`fresh`).  Normal deduction's requirements say at which symbols an admitted deconstruction
rewrites (`rewrites`), where the criteria close a deconstruction that concludes its own
application. -/
structure Enabled (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) where
  order : DeductionOrder.Requirements registry heads
  fresh : DeductionOrder.FreshRequirements registry order.deduction.deduction

/-- **The criteria up to the commutative criterion**, for a theory that proves no order closure at
a model: from normal deduction's requirements and the commutative criterion's. -/
structure UpToCommutative (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  deduction : NormalDeduction.Requirements registry
  commutative : CommutativeDeconstruction.Requirements registry

/-- **Union elements**, the criteria of a model over a union at the symbol `union`: one element out
and union elements on pairing and the merges (`Builtin.unionCriteria`), in place of the built-in
ones until deconstruction before construction is proved under a union. -/
structure Enabled.Union (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) where
  union : Sig.FunSym
  requirements : UnionElements.Requirements registry heads union

/-- **The criteria a theory enables**, with a proof for each: at a model over the theory `T` that
passes its check (`okB`), the requirements of all of the built-in criteria where it passes `fullB`
too (`enabled`), else those up to the commutative criterion (`upTo`), which do not read fresh
names' check, so `fullB` has it; where the model passes a second check too (`strongerB`), stronger
ones (`stronger`).  `failures` names, for the message, the checks a model fails. -/
class TheoryCriteria (T : Theory) {Symbols : outParam (GTermSignature → Type)}
    [NormalizedEquationalTheory Symbols] [TheoryImpl T Symbols] where
  /-- what the criteria ask of the model, decided by the kernel there -/
  okB {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature} : OverTheory T registry S → Bool
  /-- whether the model gets all of the built-in criteria -/
  fullB {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature} :
    OverTheory T registry S → Bool := fun _ => true
  /-- the requirements of all of the built-in criteria there -/
  enabled {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
    (M : OverTheory T registry S) : okB M = true → fullB M = true →
      (heads : List (TransparentHead registry)) → Enabled registry heads
  /-- the requirements of those up to the commutative criterion there -/
  upTo {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
    (M : OverTheory T registry S) : okB M = true → UpToCommutative registry
  /-- what stronger requirements ask of the model on top -/
  strongerB {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature} :
    OverTheory T registry S → Bool := fun _ => false
  /-- the stronger requirements -/
  stronger {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}
    (M : OverTheory T registry S) : okB M = true → fullB M = true → strongerB M = true →
      (heads : List (TransparentHead registry)) → Enabled registry heads :=
    fun h hf _ heads => enabled M h hf heads
  /-- the checks of `okB` the model fails, in words -/
  failures {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature} :
    OverTheory T registry S → List String := fun _ => []

/-- Names in backquotes, for a message. -/
def quoteNames (names : List String) : String :=
  ", ".intercalate (names.map fun n => s!"`{n}`")

/-- **Why fresh names' requirements fail**: the rules with a variable of a conclusion that no
premise exposes below argument-wise symbols, or else the carrier's construction laws. -/
def freshFailure (registry : GRuleRegistry Sig) [RegistryCarrier registry] : String :=
  let rules := (registry.rules.filter fun lr =>
    !(lr.rule.grounded && lr.rule.argwiseGrounded registry.theory.argwiseAt)).map (·.name)
  if rules.isEmpty then "fresh names' requirements: the frontend could not prove the carrier's \
    construction laws"
  else s!"fresh names' requirements: these of its rules have a variable of a conclusion in no \
    subterm that a premise has below argument-wise symbols, nor from a side condition: \
    {quoteNames rules}"

end Tamalean.Metatheory.Theories
