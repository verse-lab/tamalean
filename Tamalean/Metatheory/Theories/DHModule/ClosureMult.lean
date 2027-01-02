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

namespace Tamalean.Engine.Theories.DHModule.Symbols

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- The arities of `add`, `neg` and `zero`. -/
theorem arity : TSig.funArity S.add = 2 ∧ TSig.funArity S.neg = 1 ∧ TSig.funArity S.zero = 0 :=
  (Metatheory.Theories.NormalForm.ExpRingSyms.toGroupSyms S.toRing).arity

/-- The arities of `mult` and `one`. -/
theorem arity_mult : TSig.funArity S.mult = 2 ∧ TSig.funArity S.one = 0 :=
  Metatheory.Theories.NormalForm.ExpRingSyms.arity_mult S.toRing

/-- The arities of `exp`, `DH-neutral` and `gmult`. -/
theorem arity_exp :
    TSig.funArity S.exp = 2 ∧ TSig.funArity S.neutral = 0 ∧ TSig.funArity S.gmult = 2 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

end Tamalean.Engine.Theories.DHModule.Symbols

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine

/-- The ring's five symbols, at which a carrier over the module normalizes as the module does. -/
def RingSym {TSig : GTermSignature} (S : Symbols TSig) (f : TSig.FunSym) : Prop :=
  f = S.add ∨ f = S.neg ∨ f = S.zero ∨ f = S.mult ∨ f = S.one

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

open Tamalean.Metatheory.Theories.NormalForm in
/-- **The closure at `mult`**, over the module's symbols: the ring's (`Local.multCloses`). -/
theorem DeductionLocal.multCloses {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (C : DeductionLocal registry S)
    (hmod : RingCarrier registry.theory S.toRing) (hring : ∀ f, RingSym S f → C.inT f = true)
    {D : TheoryDeduction Sig} {M : Mode registry D C.tests} (hadd : M.ClosesAt S.add)
    (hneg : M.ClosesAt S.neg) : M.ClosesAt S.mult :=
  NormalForm.Local.multCloses C hmod hring (C.admitsAt_tests _) (fun p hp h =>
    ((notFollows_start S p hp).2.1 h).elim (fun e => .inr (.inr (.inr (.inl e)))) .inl) hadd hneg

end Tamalean.Metatheory.Theories.DHModule
