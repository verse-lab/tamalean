module

public import Tamalean.Spec.Syntax.Theories.ExpRing
public import Tamalean.Spec.Syntax.Proofs.Theories.DHRing

/-!
# The equations of Diffie–Hellman over an exponent ring

The symbols of the theory (`Theories.DHRing.Symbols`) and its equations (`Theories.DHRing.eqs`).
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.DHRing

open Tamalean.Core Tamalean.Core.Normalization

/-- The seven symbols: the exponent ring's five, exponentiation and `DH-neutral`, and their
distinctness (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exponent addition, binary, associative-commutative -/
  add : TSig.FunSym
  /-- the additive inverse, unary -/
  neg : TSig.FunSym
  /-- the unit of `add`, 0-ary -/
  zero : TSig.FunSym
  /-- exponent multiplication, binary, associative-commutative -/
  mult : TSig.FunSym
  /-- the unit of `mult`, 0-ary -/
  one : TSig.FunSym
  /-- exponentiation, binary -/
  exp : TSig.FunSym
  /-- `DH-neutral`, the group's unit, 0-ary -/
  neutral : TSig.FunSym
  /-- the seven symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one, exp, neutral].Nodup

/-- The exponent ring's five symbols. -/
def Symbols.toRing {TSig : GTermSignature} (S : Symbols TSig) : ExpRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.exp, S.neutral])

/-- AC for `add` and for `mult`: one specification, two declarations. -/
def acSpec {TSig : GTermSignature} (S : Symbols TSig) : AC.ACSpec TSig where
  decls := [⟨S.add⟩, ⟨S.mult⟩]
  decls_nodup := acSpec_decls_nodup S.distinct

/-- The four rules of exponentiation. -/
def expRules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    ((.func S.exp [.metaVar ⟨0⟩, .func S.one []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)),
    -- exp(DH-neutral, x) = DH-neutral
    ((.func S.exp [.func S.neutral [], .metaVar ⟨0⟩] : GTermPattern TSig),
      (.func S.neutral [] : GTermPattern TSig)),
    -- exp(exp(x, y), z) = exp(x, y * z)
    ((.func S.exp [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] :
        GTermPattern TSig),
      (.func S.exp [.metaVar ⟨0⟩, .func S.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] :
        GTermPattern TSig)),
    -- exp(x, zero) = DH-neutral
    ((.func S.exp [.metaVar ⟨0⟩, .func S.zero []] : GTermPattern TSig),
      (.func S.neutral [] : GTermPattern TSig)) ]

/-- The rules besides AC: the ring's four, then exponentiation's four. -/
def rules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  ExpRing.rules S.toRing ++ expRules S

/-- **The theory**: AC for `add` and `mult`, then the eight rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  (acSpec S).equations ++ rules S

end Tamalean.Theories.DHRing
