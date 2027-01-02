module

public import Tamalean.Metatheory.Theories.NormalForm.RingProduct
public import Tamalean.Metatheory.Theories.DHModule.Deduction

/-!
# The closure at `mult`, over the module

The module's exponents are a commutative ring (`RingSym`), so the closure at `mult` is any such
ring's (`NormalForm/RingProduct.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine

/-- The ring's five symbols, at which a carrier over the module normalizes as the module does. -/
def RingSym {TSig : GTermSignature} (S : Symbols TSig) (f : TSig.FunSym) : Prop :=
  f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

omit [Destructors Sig.toGTermSignature] in
/-- The arities of `mult` and `one`. -/
theorem DeductionRequirements.arities_mult (S : Symbols Sig.toGTermSignature) :
    Sig.funArity S.mult = 2 ∧ Sig.funArity S.one = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

open Tamalean.Metatheory.Theories.NormalForm in
/-- **The closure at `mult`**, over the module's symbols: the ring's (`Local.multCloses`). -/
theorem DeductionLocal.multCloses {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (C : DeductionLocal registry S)
    (hmod : RingCarrier registry.theory S.toRing) (hring : ∀ f, RingSym S f → C.inT f = true)
    {D : TheoryDeduction Sig} {M : Mode registry D C.tests} (hadd : M.ClosesAt S.add) :
    M.ClosesAt S.mult :=
  NormalForm.Local.multCloses C hmod hring (notFollows_ring S) hadd

end Tamalean.Metatheory.Theories.DHModule
