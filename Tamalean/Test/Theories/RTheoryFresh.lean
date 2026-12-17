module

public import Tamalean.Metatheory.Theory.RTheoryFreshSound
import Tamalean.Metatheory

/-!
# The strong-law rewrite carrier: tripwires

Definitional tripwires for `Tamalean/Metatheory/Theory/RTheoryFreshSound.lean`, and two sanity checks of
the freshness test on a concrete signature.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.RTheoryFresh

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

section
open Tamalean.Engine.GTheory
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **Tripwire**: with no rules, the strong-law rewrite carrier is the AC carrier —
definitionally, exactly as `ofRTheory_ofAC_normTerm` is for the weak one. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheoryFresh (RTheory.ofAC A) (RTheory.ofAC_rNorm_not_fresh A)).normTerm
      = (ofACSpec A).normTerm := rfl

/-- …and the flag the whole exercise is about now agrees with the AC carrier's too. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheoryFresh (RTheory.ofAC A) (RTheory.ofAC_rNorm_not_fresh A)).freshSafe
      = (ofACSpec A).freshSafe := rfl

/-- The degenerate instance passes the test by computation. -/
example (A : AC.ACSpec TSig) : (RTheory.ofAC A).rules.noFreshCollapse = true := rfl

/-- Tripwire for the derived version: pure AC, test discharged by `rfl`. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheoryFreshOfRules (RTheory.ofAC A) rfl).normTerm = (ofACSpec A).normTerm := rfl

example (A : AC.ACSpec Sig.toGTermSignature) : (acBuiltinsOnly A).freshSafe = true := rfl

/-- …and it is still the AC carrier's normalizer, definitionally. -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (acBuiltinsOnly A).normTerm = (ofACSpec A).normTerm := rfl

end

/-! Two sanity checks on the test itself, over a concrete signature. -/

section Sanity

private inductive SanityFun where
  | f
  | g
  deriving DecidableEq

private def sigT : GTermSignature where
  FunSym := SanityFun
  funArity := fun _ => 1
  funName := fun _ => "f"
  funSymbols := [.f, .g]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
private instance : Destructors sigT := .none _

/-- A unit law `f(x, c) = x` is rejected: its right-hand side is a bare metavariable. -/
example : Equations.noFreshCollapse
    ([(GTermPattern.func (TSig := sigT) SanityFun.f [.metaVar ⟨0⟩, .const "c"],
      GTermPattern.metaVar ⟨0⟩)] : Equations sigT) = false := rfl

/-- A shape-preserving rule `f(x) = g(x)` is accepted. -/
example : Equations.noFreshCollapse
    ([(GTermPattern.func (TSig := sigT) SanityFun.f [.metaVar ⟨0⟩],
      GTermPattern.func SanityFun.g [.metaVar ⟨0⟩])] : Equations sigT) = true := rfl

end Sanity

end Tamalean.Test.Theories.RTheoryFresh
