module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of the Diffie–Hellman monoid

The symbols of the theory (`Theories.DHMonoid.Symbols`) and its equations
(`Theories.DHMonoid.eqs`).  Moved from `Engine/Theory/DHMonoidNormalize.lean`, which keeps the
normalizer.
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.DHMonoid

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-- The four symbols of the DH monoid, and their distinctness (`by decide` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- `DH-neutral`, the absorbing base, 0-ary -/
  neutral : TSig.FunSym
  /-- the four symbols are pairwise distinct -/
  distinct : [exp, mult, one, neutral].Nodup

/-- The four inverse-free rules of Tamarin's DH theory, read as equations. -/
def rules (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    ((.func S.exp [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- exp(DH-neutral, x) = DH-neutral
    ((.func S.exp [.func S.neutral [], .metaVar ⟨0⟩] : GTermPattern TSig),
      (.func S.neutral [] : GTermPattern TSig)),
    -- exp(exp(x, y), z) = exp(x, mult(y, z))
    ((.func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] :
        GTermPattern TSig),
      (.func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] :
        GTermPattern TSig)),
    -- mult(x, one) = x
    ((.func S.mult [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)) ]

/-- **The DH monoid theory**: AC for `mult`, then the four rules. -/
def eqs (S : Symbols TSig) : Equations TSig :=
  (AC.acSpec₁ S.mult).equations ++ rules S

end Tamalean.Theories.DHMonoid
