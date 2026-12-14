module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of exclusive or

The equations of xor (`Theories.Xor.xorEqs`).
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.Xor

open Tamalean.Core Tamalean.Core.Normalization

/-- The xor equations, AC first: `(acSpec₁ xr).equations ++ [x ⊕ 0 = x, x ⊕ x = 0]`. -/
def xorRules {TSig : GTermSignature} (xr zr : TSig.FunSym) : Equations TSig :=
  [((.func xr [.metaVar ⟨0⟩, .func zr []] : GTermPattern TSig), (.metaVar ⟨0⟩ : GTermPattern TSig)),
   ((.func xr [.metaVar ⟨0⟩, .metaVar ⟨0⟩] : GTermPattern TSig), (.func zr [] : GTermPattern TSig))]

def xorEqs {TSig : GTermSignature} (xr zr : TSig.FunSym) : Equations TSig :=
  (AC.acSpec₁ xr).equations ++ xorRules xr zr

end Tamalean.Theories.Xor
