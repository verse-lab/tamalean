module

public import Tamalean.Spec.Syntax.Theories.DHRing

/-!
# The equations of the Diffie–Hellman module

The symbols of the theory (`Theories.DHModule.Symbols`) and its equations
(`Theories.DHModule.eqs`).  Moved from `Engine/Theory/DHModuleNormalize.lean`, which keeps the
normalizer.
-/

@[expose] public section

open Tamalean.Core

namespace Tamalean.Theories.DHModule

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-- The eight symbols: exponentiation over the exponent ring's seven and the product of group
elements, and their distinctness (`by decide` at a concrete signature). -/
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
  /-- `DH-neutral`, the unit of `gmult`, 0-ary -/
  neutral : TSig.FunSym
  /-- the product of group elements, binary, associative-commutative -/
  gmult : TSig.FunSym
  /-- the eight symbols are pairwise distinct -/
  distinct : [add, neg, zero, mult, one, exp, neutral, gmult].Nodup

/-- Exponentiation over the exponent ring: the seven symbols but `gmult`. -/
abbrev Symbols.toDHRing (S : Symbols TSig) : DHRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  exp := S.exp
  neutral := S.neutral
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.gmult])

/-- AC for `add`, `mult` and `gmult`: one specification, three declarations. -/
def acSpec (S : Symbols TSig) : AC.ACSpec TSig where
  decls := [⟨S.add⟩, ⟨S.mult⟩, ⟨S.gmult⟩]
  decls_nodup := by
    have h := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, ne_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    exact ⟨⟨h.1.2.2.1, h.1.2.2.2.2.2.2⟩, h.2.2.2.1.2.2.2⟩

/-- The three rules of the module besides those of exponentiation over the ring. -/
def modRules (S : Symbols TSig) : Equations TSig :=
  [ -- exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    ((.func S.exp [.func S.gmult [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] : GTermPattern TSig),
      (.func S.gmult [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩],
        .func S.exp [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig)),
    -- gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    ((.func S.gmult [.func S.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func S.exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩]] : GTermPattern TSig),
      (.func S.exp [.metaVar ⟨0⟩, .func S.add [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig)),
    -- gmult(x, DH-neutral) = x
    ((.func S.gmult [.metaVar ⟨0⟩, .func S.neutral []] : GTermPattern TSig),
      (.metaVar ⟨0⟩ : GTermPattern TSig)) ]

/-- The rules besides AC: those of exponentiation over the ring, then the module's three. -/
def rules (S : Symbols TSig) : Equations TSig :=
  DHRing.rules S.toDHRing ++ modRules S

/-- **The theory**: AC for `add`, `mult` and `gmult`, then the eleven rules. -/
def eqs (S : Symbols TSig) : Equations TSig :=
  (acSpec S).equations ++ rules S

end Tamalean.Theories.DHModule
