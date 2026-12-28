module

public import Tamalean.Metatheory.Theory.RTheoryFreshSound
import Tamalean.Metatheory

/-!
# The strong freshness law of a rewrite carrier

The carrier of a rewrite theory with no rules is the AC normalizer with the strong freshness law; a
destructor layer fails the test; and two sanity checks of the test on a concrete signature.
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

/-- With no rules, the carrier normalizes by the AC normalizer, definitionally… -/
example (A : AC.ACSpec Sig.toGTermSignature) :
    (ofRTheory (RTheory.ofAC A)).normTerm = AC.acNorm A := rfl

/-- …and has the strong freshness law, by computation. -/
example (A : AC.ACSpec Sig.toGTermSignature) : (ofRTheory (RTheory.ofAC A)).freshSafe = true := rfl

/-- The test rejects every destructor layer with a rule whose right side is a variable, as it must:
`fst(<~n, y>)` normalizes to `~n`. -/
theorem destructor_noFreshCollapse_eq_false (D : DestructorRules TSig) {r : GRewriteRule TSig}
    (hr : r ∈ D.rules) {x : TermMetaId} (hx : r.rhs = .metaVar x) :
    D.equations.noFreshCollapse = false := by
  by_contra hcon
  rw [Bool.not_eq_false] at hcon
  obtain ⟨-, hrhs⟩ := Equations.noFreshCollapse_mem hcon (D.mem_equations hr)
  rw [hx] at hrhs
  simp [GTermPattern.neverFresh] at hrhs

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
