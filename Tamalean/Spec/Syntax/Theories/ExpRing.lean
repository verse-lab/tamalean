module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of the exponent ring

The symbols of the theory (`Theories.ExpRing.Symbols`) and its equations (`Theories.ExpRing.eqs`).
Moved from `Engine/Theory/ExpRingNormalize.lean`, which keeps the normalizer.
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.ExpRing

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-- The five symbols of the exponent ring, and their distinctness (`by decide` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- addition, binary, associative-commutative -/
  add : TSig.FunSym
  /-- the additive inverse, unary -/
  neg : TSig.FunSym
  /-- the unit of `add`, 0-ary -/
  zero : TSig.FunSym
  /-- multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- the five symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one].Nodup

/-- The four rules of a commutative ring besides AC (`x, y, z` = metavariables 0, 1, 2). -/
def rules (S : Symbols TSig) : Equations TSig :=
  [ -- x + zero = x
    ((.func S.add [.metaVar ⟨0⟩, .func S.zero []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- x + neg(x) = zero
    ((.func S.add [.metaVar ⟨0⟩, .func S.neg [.metaVar ⟨0⟩]] : GTermPattern TSig),
      (.func S.zero [] : GTermPattern TSig)),
    -- x * one = x
    ((.func S.mult [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- x * (y + z) = x * y + x * z
    ((.func S.mult [.metaVar ⟨0⟩, .func S.add [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig),
      (.func S.add [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func S.mult [.metaVar ⟨0⟩, .metaVar ⟨2⟩]] : GTermPattern TSig)) ]

/-- **The exponent ring theory**: AC for `add`, AC for `mult`, then the four rules. -/
def eqs (S : Symbols TSig) : Equations TSig :=
  (AC.acSpec₁ S.add).equations ++ (AC.acSpec₁ S.mult).equations ++ rules S

end Tamalean.Theories.ExpRing
