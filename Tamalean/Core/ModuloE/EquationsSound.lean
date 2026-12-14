module

public import Tamalean.Engine.ModuloE.Equations

/-!
# Equality modulo `E`: the proofs

`EquationalEq.mono`: equality modulo a list of equations is equality modulo every larger list.  The
code they are about is in `Equations.lean`.
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Spec.Syntax

open Tamalean.Core
variable {TSig : GTermSignature}

/-! ## Equational theories and their closure -/

/-- Enlarging the theory only adds equalities.  Needed whenever a normalizer is
certified against *one* declaration's equations and then installed in a spec that
carries several (`AC.eq_swap`). -/
theorem EquationalEq.mono {E E' : Equations TSig} (hsub : E ⊆ E') {s t : GTerm TSig}
    (h : EquationalEq E s t) : EquationalEq E' s t := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => EquationalEqList E' as bs) with
  | refl t => exact .refl t
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih => exact .congr ih
  | equation hmem tv => exact .equation (hsub hmem) tv
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

end Tamalean.Spec.Syntax
