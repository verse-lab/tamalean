module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theories.NormalForm.Deduction

/-!
# The built-in redundancy criteria over the module

A model over `diffie-hellman-additive` gets the built-in criteria with Tamarin's normal-form tests
(`NormalForm.deduction`), where `add`, `mult`, `exp` and `gmult` are `single`: two
deconstructions in a row at one of them are one, with the product (or sum) of their keys.  The
requirements are the generic ones (`NormalForm.Requirements`), and so are the closures at `add`,
`neg` and `zero`, an abelian group's (`NormalForm/GroupNeg.lean`, `GroupSum.lean`), and at `mult`,
a commutative ring's (`NormalForm/RingProduct.lean`).  What is about the module is the closures
at `exp` and `gmult` (`ClosureExp.lean`), the carrier facts, and the carrier's construction laws
(`Construction.lean`), from which the criteria are sound with no gap left
(`DeductionRequirements.holds_iff_module`, `OrderKept.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Spec.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The symbols whose deconstruction at the first argument does not follow itself. -/
def single (S : Symbols Sig.toGTermSignature) : List Sig.FunSym := [S.add, S.mult, S.exp, S.gmult]

/-- The arities of `add`, `neg` and `zero`. -/
theorem DeductionRequirements.arities (S : Symbols Sig.toGTermSignature) :
    Sig.funArity S.add = 2 ∧ Sig.funArity S.neg = 1 ∧ Sig.funArity S.zero = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `neg` and `zero` are no symbols of `single`. -/
theorem not_single (S : Symbols Sig.toGTermSignature) : S.neg ∉ single S ∧ S.zero ∉ single S := by
  simp only [single, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> intro e <;>
    (have h := S.distinct; rw [e] at h; simp at h)

/-- **What the criteria need of a registry over the module**: the generic requirements, with
`single`. -/
abbrev DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type :=
  NormalForm.Requirements registry (single S)

end Tamalean.Metatheory.Theories.DHModule
