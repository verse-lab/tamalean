module

public import Tamalean.Spec.Syntax.Theories.AC

/-!
# The equations of the Diffie–Hellman group

The symbols of the theory (`Theories.DHGroup.Symbols`) and its equations (`Theories.DHGroup.eqs`).
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization

/-- The five symbols of the DH group, and their distinctness (`by decide` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the group inverse, unary -/
  inv : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- `DH-neutral`, the absorbing base, 0-ary -/
  neutral : TSig.FunSym
  /-- the five symbols are pairwise distinct -/
  distinct : [exp, mult, inv, one, neutral].Nodup

/-- Tamarin's thirteen DH rules, read as equations (`x, y, z` = metavariables 0, 1, 2).
Only part of the theory: the theory, `DHGroup.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- 1. exp(x, one) = x
    ((.func S.exp [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- 2. exp(DH-neutral, x) = DH-neutral
    ((.func S.exp [.func S.neutral [], .metaVar ⟨0⟩] : GTermPattern TSig),
      (.func S.neutral [] : GTermPattern TSig)),
    -- 3. exp(exp(x, y), z) = exp(x, mult(y, z))
    ((.func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] :
        GTermPattern TSig),
      (.func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] :
        GTermPattern TSig)),
    -- 4. inv(inv(x)) = x
    ((.func S.inv [.func S.inv [.metaVar ⟨0⟩]] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- 5. inv(one) = one
    ((.func S.inv [.func S.one []] : GTermPattern TSig),
      (.func S.one [] : GTermPattern TSig)),
    -- 6. inv(mult(x, inv(y))) = mult(y, inv(x))
    ((.func S.inv [.func S.mult [.metaVar ⟨0⟩, .func S.inv [.metaVar ⟨1⟩]]] :
        GTermPattern TSig),
      (.func S.mult [.metaVar ⟨1⟩, .func S.inv [.metaVar ⟨0⟩]] : GTermPattern TSig)),
    -- 7. mult(mult(x, y), inv(x)) = y
    ((.func S.mult [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func S.inv [.metaVar ⟨0⟩]] :
        GTermPattern TSig),
      (.metaVar ⟨1⟩ : GTermPattern TSig)),
    -- 8. mult(x, inv(x)) = one
    ((.func S.mult [.metaVar ⟨0⟩, .func S.inv [.metaVar ⟨0⟩]] : GTermPattern TSig),
      (.func S.one [] : GTermPattern TSig)),
    -- 9. mult(x, one) = x
    ((.func S.mult [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- 10. mult(mult(x, y), inv(mult(x, z))) = mult(y, inv(z))
    ((.func S.mult [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func S.inv [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨2⟩]]] : GTermPattern TSig),
      (.func S.mult [.metaVar ⟨1⟩, .func S.inv [.metaVar ⟨2⟩]] : GTermPattern TSig)),
    -- 11. mult(x, inv(mult(x, y))) = inv(y)
    ((.func S.mult [.metaVar ⟨0⟩, .func S.inv [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]] :
        GTermPattern TSig),
      (.func S.inv [.metaVar ⟨1⟩] : GTermPattern TSig)),
    -- 12. mult(mult(x, inv(y)), inv(z)) = mult(x, inv(mult(y, z)))
    ((.func S.mult [.func S.mult [.metaVar ⟨0⟩, .func S.inv [.metaVar ⟨1⟩]],
        .func S.inv [.metaVar ⟨2⟩]] : GTermPattern TSig),
      (.func S.mult [.metaVar ⟨0⟩, .func S.inv [.func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]] :
        GTermPattern TSig)),
    -- 13. mult(inv(x), inv(y)) = inv(mult(x, y))
    ((.func S.mult [.func S.inv [.metaVar ⟨0⟩], .func S.inv [.metaVar ⟨1⟩]] :
        GTermPattern TSig),
      (.func S.inv [.func S.mult [.metaVar ⟨0⟩, .metaVar ⟨1⟩]] : GTermPattern TSig)) ]

/-- **The DH group theory**: AC for `mult`, then Tamarin's thirteen rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.mult ++ eqsWithoutAC S

end Tamalean.Theories.DHGroup
