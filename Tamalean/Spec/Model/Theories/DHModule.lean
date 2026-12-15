module

public import Tamalean.Spec.Model.BuiltinTheory
public import Tamalean.Spec.Model.Theories.DHRing

/-!
# The equations of the Diffie–Hellman module

The symbols of the theory (`Theories.DHModule.Symbols`) and its equations
(`Theories.DHModule.eqs`).
-/

@[expose] public section

namespace Tamalean.Spec.Theories.DHModule

open GTermPattern (x y z)

/-- The eight symbols: exponentiation over the exponent ring's seven and the product of group
elements, their distinctness and their arities (`by decide` at a concrete signature). -/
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
  /-- the arity per symbol -/
  arities : [add, neg, zero, mult, one, exp, neutral, gmult].map TSig.funArity =
    [2, 1, 0, 2, 0, 2, 0, 2]

/-- Exponentiation over the exponent ring: the seven symbols but `gmult`. -/
abbrev Symbols.toDHRing {TSig : GTermSignature} (S : Symbols TSig) : DHRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  exp := S.exp
  neutral := S.neutral
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.gmult])
  arities := by simpa using congrArg (List.take 7) S.arities

/-- The three rules of the module besides those of exponentiation over the ring. -/
def modRules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(gmult(x, y), z) = gmult(exp(x, z), exp(y, z))
    (.func S.exp [.func S.gmult [x, y], z], .func S.gmult [.func S.exp [x, z], .func S.exp [y, z]]),
    -- gmult(exp(x, y), exp(x, z)) = exp(x, y + z)
    (.func S.gmult [.func S.exp [x, y], .func S.exp [x, z]], .func S.exp [x, .func S.add [y, z]]),
    -- gmult(x, DH-neutral) = x
    (.func S.gmult [x, .func S.neutral []], x) ]

/-- The rules besides AC: those of exponentiation over the ring, then the module's three.
Only part of the theory: the theory, `DHModule.eqs`, adds AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  DHRing.eqsWithoutAC S.toDHRing ++ modRules S

/-- **The theory**: AC for `add`, `mult` and `gmult`, then the eleven rules. -/
def eqs {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  AC.equations S.add ++ AC.equations S.mult ++ AC.equations S.gmult ++ eqsWithoutAC S

/-- **The builtin `diffie-hellman-additive`**: its eight symbols, its equations, and no attacker
rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  symbols S := [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult]
  equations := eqs
  attackerRules _ := []

end Tamalean.Spec.Theories.DHModule
