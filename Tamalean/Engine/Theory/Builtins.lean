module

public import Tamalean.Engine.Theory.EquationalTheory
public import Tamalean.Spec.Model.Proofs.Pattern

/-!
# The builtins' symbols, as the engine names them

The engine and its proofs name an equational builtin's symbols by a structure with their arities
(`Theories.Xor.Symbols`, …), with an instance of `EquationalTheory` each.  The structure implements
the builtin's theory in `Tamalean/Spec/Model/Theories/` (`TheoryImpl`): in a signature that
interprets the builtin, its symbols are the builtin's declarations' images (`Theories.Xor.impl`), at
which the equations are the builtin's, by `rfl`.  Diffie–Hellman's are Tamarin's thirteen rules in
place of the specification's axioms; its implementation is with the proof that they prove the same
(`Metatheory.Theories.DHGroup.impl`).

The rules the engine's normalizers are proved against are listed here, in the order the proofs
read them (`Theories.Xor.eqsWithoutAC`, …).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.Xor

open GTermPattern (x)

/-- The two symbols of xor: the binary `xor` and its unit `zero`, a 0-ary function symbol, and
their arities (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- exclusive or, binary, associative-commutative -/
  xor : TSig.FunSym
  /-- the unit of `xor`, 0-ary -/
  zero : TSig.FunSym
  /-- the arity per symbol -/
  arities : [xor, zero].map TSig.funArity = [2, 0]

/-- The xor equations besides AC: `x ⊕ 0 = x` and `x ⊕ x = 0`.
Only part of the theory: its equations (`equationalTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- x ⊕ zero = x
    (.func S.xor [x, .func S.zero []], x),
    -- x ⊕ x = zero
    (.func S.xor [x, x], .func S.zero []) ]

/-- **Xor**, over its two symbols. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Spec.Theories.AC.equations S.xor ++ eqsWithoutAC S

/-- **The specification's xor**: in a signature that interprets it, its two declarations. -/
instance impl : TheoryImpl Spec.Theories.Xor.theory Symbols where
  symbolsIn ι :=
    ⟨ι.fn Spec.Theories.Xor.xor.sym, ι.fn Spec.Theories.Xor.zero.sym,
      by simp only [List.map, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

end Tamalean.Engine.Theories.Xor

namespace Tamalean.Engine.Theories.DHGroup

open GTermPattern (x y z)

/-- The five symbols of the DH group, their distinctness and their arities (`by decide` at a
concrete signature). -/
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
  /-- the arity per symbol -/
  arities : [exp, mult, inv, one, neutral].map TSig.funArity = [2, 2, 1, 0, 0]

/-- Tamarin's thirteen DH rules, read as equations.
Only part of the theory: its equations (`equationalTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- 1. exp(x, one) = x
    (.func S.exp [x, .func S.one []], x),
    -- 2. exp(DH-neutral, x) = DH-neutral
    (.func S.exp [.func S.neutral [], x], .func S.neutral []),
    -- 3. exp(exp(x, y), z) = exp(x, mult(y, z))
    (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    -- 4. inv(inv(x)) = x
    (.func S.inv [.func S.inv [x]], x),
    -- 5. inv(one) = one
    (.func S.inv [.func S.one []], .func S.one []),
    -- 6. inv(mult(x, inv(y))) = mult(y, inv(x))
    (.func S.inv [.func S.mult [x, .func S.inv [y]]], .func S.mult [y, .func S.inv [x]]),
    -- 7. mult(mult(x, y), inv(x)) = y
    (.func S.mult [.func S.mult [x, y], .func S.inv [x]], y),
    -- 8. mult(x, inv(x)) = one
    (.func S.mult [x, .func S.inv [x]], .func S.one []),
    -- 9. mult(x, one) = x
    (.func S.mult [x, .func S.one []], x),
    -- 10. mult(mult(x, y), inv(mult(x, z))) = mult(y, inv(z))
    (.func S.mult [.func S.mult [x, y], .func S.inv [.func S.mult [x, z]]],
      .func S.mult [y, .func S.inv [z]]),
    -- 11. mult(x, inv(mult(x, y))) = inv(y)
    (.func S.mult [x, .func S.inv [.func S.mult [x, y]]], .func S.inv [y]),
    -- 12. mult(mult(x, inv(y)), inv(z)) = mult(x, inv(mult(y, z)))
    (.func S.mult [.func S.mult [x, .func S.inv [y]], .func S.inv [z]],
      .func S.mult [x, .func S.inv [.func S.mult [y, z]]]),
    -- 13. mult(inv(x), inv(y)) = inv(mult(x, y))
    (.func S.mult [.func S.inv [x], .func S.inv [y]], .func S.inv [.func S.mult [x, y]]) ]

/-- **Diffie–Hellman**, over its five symbols, by Tamarin's thirteen rules. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Spec.Theories.AC.equations S.mult ++ eqsWithoutAC S

end Tamalean.Engine.Theories.DHGroup

namespace Tamalean.Engine.Theories.ExpRing

open GTermPattern (x y z)

/-- The five symbols of the exponent ring, their distinctness and their arities (`by decide` at
a concrete signature). -/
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
  /-- the arity per symbol -/
  arities : [add, neg, zero, mult, one].map TSig.funArity = [2, 1, 0, 2, 0]

/-- The four rules of a commutative ring besides AC.
Only part of a theory: the module's equations (`DHModule.equationalTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- x + zero = x
    (.func S.add [x, .func S.zero []], x),
    -- x + neg(x) = zero
    (.func S.add [x, .func S.neg [x]], .func S.zero []),
    -- x * one = x
    (.func S.mult [x, .func S.one []], x),
    -- x * (y + z) = x * y + x * z
    (.func S.mult [x, .func S.add [y, z]], .func S.add [.func S.mult [x, y], .func S.mult [x, z]]) ]

end Tamalean.Engine.Theories.ExpRing

namespace Tamalean.Engine.Theories.DHRing

open GTermPattern (x y z)

/-- The seven symbols: the exponent ring's five, exponentiation and `DH-neutral`, their
distinctness and their arities (`by decide` at a concrete signature). -/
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
  /-- the arity per symbol -/
  arities : [add, neg, zero, mult, one, exp, neutral].map TSig.funArity = [2, 1, 0, 2, 0, 2, 0]

/-- The exponent ring's five symbols. -/
def Symbols.toRing {TSig : GTermSignature} (S : Symbols TSig) : ExpRing.Symbols TSig where
  add := S.add
  neg := S.neg
  zero := S.zero
  mult := S.mult
  one := S.one
  distinct := S.distinct.sublist (List.sublist_append_left _ [S.exp, S.neutral])
  arities := by simpa using congrArg (List.take 5) S.arities

/-- The four rules of exponentiation. -/
def expRules {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- exp(x, one) = x
    (.func S.exp [x, .func S.one []], x),
    -- exp(DH-neutral, x) = DH-neutral
    (.func S.exp [.func S.neutral [], x], .func S.neutral []),
    -- exp(exp(x, y), z) = exp(x, y * z)
    (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    -- exp(x, zero) = DH-neutral
    (.func S.exp [x, .func S.zero []], .func S.neutral []) ]

/-- The rules besides AC: the ring's four, then exponentiation's four.
Only part of a theory: the module's equations (`DHModule.equationalTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  ExpRing.eqsWithoutAC S.toRing ++ expRules S

end Tamalean.Engine.Theories.DHRing

namespace Tamalean.Engine.Theories.DHModule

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
Only part of the theory: its equations (`equationalTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  DHRing.eqsWithoutAC S.toDHRing ++ modRules S

/-- The exponent ring's five symbols. -/
abbrev Symbols.toRing {TSig : GTermSignature} (S : Symbols TSig) : ExpRing.Symbols TSig :=
  S.toDHRing.toRing

/-- **Additive Diffie–Hellman**, over its eight symbols. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S :=
    Spec.Theories.AC.equations S.add ++ Spec.Theories.AC.equations S.mult ++
      Spec.Theories.AC.equations S.gmult ++ eqsWithoutAC S

open Spec.Theories.DHModule in
/-- **The specification's additive Diffie–Hellman**: in a signature that interprets it, its eight
declarations. -/
instance impl : TheoryImpl Spec.Theories.DHModule.theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ add.sym, ρ neg.sym, ρ zero.sym, ρ mult.sym, ρ one.sym, ρ exp.sym, ρ neutral.sym,
      ρ gmult.sym,
      ι.nodup_map
        (l := [add.sym, neg.sym, zero.sym, mult.sym, one.sym, exp.sym, neutral.sym, gmult.sym])
        (by decide), by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

end Tamalean.Engine.Theories.DHModule

namespace Tamalean.Engine.Theories.Multiset

/-- The symbol of the multiset theory, the union `mun`, and its arity (`by rfl` at a concrete
signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- the union -/
  mun : TSig.FunSym
  /-- the arity of `mun` -/
  arities : [mun].map TSig.funArity = [2]

/-- Two records are equal when their symbols are. -/
instance {TSig : GTermSignature} : DecidableEq (Symbols TSig) := fun a b =>
  if h : a.mun = b.mun then
    isTrue (by cases a; cases b; cases h; rfl)
  else
    isFalse fun e => h (e ▸ rfl)

/-- The rule that takes a union apart is a valid rule of the attacker, at any binary symbol. -/
theorem takeApart_valid (Sig : GProtocolSignature) (mun : Sig.FunSym)
    (h : Sig.funArity mun = 2) :
    ({ name := s!"take_apart_{Sig.funName mun}"
       params := [⟨0⟩, ⟨1⟩]
       premises := [.K (.func mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩])]
       actions := []
       conclusions := [.K (.metaVar ⟨0⟩)] } : GProtocolRule Sig).valid .attacker = true := by
  simp [GProtocolRule.valid, GProtocolRule.wellScoped, GProtocolRule.metas,
    GProtocolRule.wellFormed, h]

/-- `[K(x ++ y)] --> [K(x)]` at the union `S.mun` (`Spec.Theories.Multiset.takeApart`). -/
def takeApart (Sig : GProtocolSignature) (S : Symbols Sig.toGTermSignature) :
    GLawfulProtocolRule Sig where
  rule :=
    { name := s!"take_apart_{Sig.funName S.mun}"
      params := [⟨0⟩, ⟨1⟩]
      premises := [.K (.func S.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩])]
      actions := []
      conclusions := [.K (.metaVar ⟨0⟩)] }
  role := .attacker
  valid := takeApart_valid Sig S.mun (by simpa using S.arities)

/-- **Multiset**, over its symbol: union is associative and commutative. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Spec.Theories.AC.equations S.mun

/-- **The specification's multiset**: in a signature that interprets it, its declaration. -/
instance impl : TheoryImpl Spec.Theories.Multiset.theory Symbols where
  symbolsIn ι :=
    ⟨ι.fn Spec.Theories.Multiset.mun.sym, by simp only [List.map, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

end Tamalean.Engine.Theories.Multiset

namespace Tamalean.Engine.Theories.AdditiveHomomorphicEncryption

open GTermPattern (x y z)

/-- The nine symbols of additively homomorphic encryption, their distinctness and their arities
(`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption, binary: plaintext, key -/
  henc : TSig.FunSym
  /-- decryption, binary: ciphertext, secret key -/
  hdec : TSig.FunSym
  /-- the public key of a secret key, unary -/
  hpk : TSig.FunSym
  /-- the sum of ciphertexts, binary, associative and commutative -/
  hadd : TSig.FunSym
  /-- the inverse of a ciphertext, unary -/
  hneg : TSig.FunSym
  /-- the unit of `hadd`, 0-ary -/
  hzero : TSig.FunSym
  /-- the sum of plaintexts, binary, associative and commutative -/
  padd : TSig.FunSym
  /-- the inverse of a plaintext, unary -/
  pneg : TSig.FunSym
  /-- the unit of `padd`, 0-ary -/
  pzero : TSig.FunSym
  /-- the nine symbols are pairwise distinct -/
  distinct : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].Nodup
  /-- the arity per symbol -/
  arities : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].map TSig.funArity =
    [2, 2, 1, 2, 1, 0, 2, 1, 0]

/-- The six equations besides AC.
Only part of the theory: its equations (`equationalTheory`) add AC. -/
def eqsWithoutAC {TSig : GTermSignature} (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- padd(x, pneg(x)) = pzero
    (.func S.padd [x, .func S.pneg [x]], .func S.pzero []),
    -- hadd(x, hzero) = x
    (.func S.hadd [x, .func S.hzero []], x),
    -- hadd(x, hneg(x)) = hzero
    (.func S.hadd [x, .func S.hneg [x]], .func S.hzero []),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]],
      .func S.henc [.func S.padd [x, y], z]),
    -- hdec(henc(x, hpk(y)), y) = x
    (.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x) ]

/-- **Additively homomorphic encryption**, over its nine symbols. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S :=
    Spec.Theories.AC.equations S.padd ++ Spec.Theories.AC.equations S.hadd ++ eqsWithoutAC S

open Spec.Theories.AdditiveHomomorphicEncryption in
/-- **The specification's additively homomorphic encryption**: in a signature that interprets it,
its nine declarations. -/
instance impl : TheoryImpl Spec.Theories.AdditiveHomomorphicEncryption.theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ henc.sym, ρ hdec.sym, ρ hpk.sym, ρ hadd.sym, ρ hneg.sym, ρ hzero.sym, ρ padd.sym,
      ρ pneg.sym, ρ pzero.sym,
      ι.nodup_map
        (l := [henc.sym, hdec.sym, hpk.sym, hadd.sym, hneg.sym, hzero.sym, padd.sym, pneg.sym,
          pzero.sym])
        (by decide), by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

end Tamalean.Engine.Theories.AdditiveHomomorphicEncryption
