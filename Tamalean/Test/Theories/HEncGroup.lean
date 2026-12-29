module

public import Tamalean.Metatheory.Theories.SymbolNormalizer

/-!
# Additively homomorphic encryption over groups, as a table

Public-key encryption `henc(m, hpk(k))` with decryption `hdec`, whose ciphertexts form an abelian
group (`hadd`, `hneg`, `hzero`) and add by adding their plaintexts, which form one too (`padd`,
`pneg`, `pzero`), one ciphertext per key (`theory`):

    hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)      hdec(henc(x, hpk(y)), y) = x

Its normalizer is a table of the builder's primitives (`perSymbol`):

    hpk, hzero, pzero: kept
    padd: group pneg pzero                          pneg: its inverse
    hadd: group hneg hzero, linear henc 0 padd      hneg: its inverse
    henc: rule henc(pzero, z) ⇒ hzero
    hdec: rules hdec(henc(x, hpk(y)), y) ⇒ x, hdec(hzero, y) ⇒ pzero

A sum of ciphertexts keeps one per key, positive: `hneg(henc(m, k))` is `henc(pneg(m), k)`.  The
two rules besides the theory's equations hold: `henc(pzero, z) = hzero` is the group's unit rule
(`UnitRuleOf`), and `hdec(hzero, y) = pzero` decryption's unit instance (`UnitInstance`).

The laws (`laws`) are the table's (`symbol_normalizer_laws`): nothing but the table is written.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.HEncGroup

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories
  Tamalean.Metatheory.Theories.SymbolNormalizer
open GTermPattern (x y z)

/-- The nine symbols of the theory, their distinctness and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- encryption, binary: plaintext, key -/
  henc : TSig.FunSym
  /-- decryption, binary: ciphertext, secret key -/
  hdec : TSig.FunSym
  /-- the public key of a secret key, unary -/
  hpk : TSig.FunSym
  /-- the sum of ciphertexts, binary -/
  hadd : TSig.FunSym
  /-- the inverse of a ciphertext, unary -/
  hneg : TSig.FunSym
  /-- the unit of `hadd`, 0-ary -/
  hzero : TSig.FunSym
  /-- the sum of plaintexts, binary -/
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

variable {TSig : GTermSignature}

/-- The six equations besides AC. -/
def eqsWithoutAC (S : Symbols TSig) : Equations TSig :=
  [ -- padd(x, pzero) = x
    (.func S.padd [x, .func S.pzero []], x),
    -- padd(x, pneg(x)) = pzero
    (.func S.padd [x, .func S.pneg [x]], .func S.pzero []),
    -- hadd(x, hzero) = x
    (.func S.hadd [x, .func S.hzero []], x),
    -- hadd(x, hneg(x)) = hzero
    (.func S.hadd [x, .func S.hneg [x]], .func S.hzero []),
    -- hadd(henc(x, z), henc(y, z)) = henc(padd(x, y), z)
    (.func S.hadd [.func S.henc [x, z], .func S.henc [y, z]], .func S.henc [.func S.padd [x, y], z]),
    -- hdec(henc(x, hpk(y)), y) = x
    (.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x) ]

def henc : Decl := ⟨"henc", 2⟩
def hdec : Decl := ⟨"hdec", 2⟩
def hpk : Decl := ⟨"hpk", 1⟩
def hadd : Decl := ⟨"hadd", 2⟩
def hneg : Decl := ⟨"hneg", 1⟩
def hzero : Decl := ⟨"hzero", 0⟩
def padd : Decl := ⟨"padd", 2⟩
def pneg : Decl := ⟨"pneg", 1⟩
def pzero : Decl := ⟨"pzero", 0⟩

/-- **The theory**: its nine declarations, AC for `padd` and `hadd`, and the six equations
above. -/
def theory : Theory where
  decls := [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero]
  equations := Theories.AC.equations padd.sym ++ Theories.AC.equations hadd.sym ++
    [(.func padd.sym [x, .func pzero.sym []], x),
      (.func padd.sym [x, .func pneg.sym [x]], .func pzero.sym []),
      (.func hadd.sym [x, .func hzero.sym []], x),
      (.func hadd.sym [x, .func hneg.sym [x]], .func hzero.sym []),
      (.func hadd.sym [.func henc.sym [x, z], .func henc.sym [y, z]],
        .func henc.sym [.func padd.sym [x, y], z]),
      (.func hdec.sym [.func henc.sym [x, .func hpk.sym [y]], y], x)]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.padd ++ Theories.AC.equations S.hadd ++ eqsWithoutAC S

/-- In a model with the theory, its nine declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ henc.sym, ρ hdec.sym, ρ hpk.sym, ρ hadd.sym, ρ hneg.sym, ρ hzero.sym, ρ padd.sym,
      ρ pneg.sym, ρ pzero.sym,
      ι.nodup_map (l := [henc.sym, hdec.sym, hpk.sym, hadd.sym, hneg.sym, hzero.sym,
        padd.sym, pneg.sym, pzero.sym]) (by decide), by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- Decryption, and decryption of the unit. -/
def decRules (S : Symbols TSig) : List (GTermPattern TSig × GTermPattern TSig) :=
  [(.func S.hdec [.func S.henc [x, .func S.hpk [y]], y], x),
    (.func S.hdec [.func S.hzero [], y], .func S.pzero [])]

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig where
  entries := [(S.henc, .root (.rules [(.func S.henc [.func S.pzero [], z], .func S.hzero [])])),
    (S.hdec, .root (.rules (decRules S))), (S.hpk, .kept),
    (S.hadd, .group S.hneg S.hzero (some (.linear S.henc 2 0 S.padd none))),
    (S.hneg, .inverse S.hadd S.hzero), (S.hzero, .kept), (S.padd, .group S.pneg S.pzero none),
    (S.pneg, .inverse S.padd S.pzero), (S.pzero, .kept)]
  nodup := S.distinct

/-! ## The laws -/

/-- **The normalizer's laws**, from the table alone. -/
theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) := by
  symbol_normalizer_laws [perSymbol, eqsWithoutAC, decRules]

open Tamalean.Metatheory.Theories in
/-- The theory with its normalizer, and the laws the frontend reads. -/
instance normalized : NormalizedEquationalTheory Symbols :=
  .ofSymbolNormalizer laws

/-! ## Normal forms, checked by the kernel -/

namespace Check

/-- The nine symbols. -/
inductive Fn where
  | henc | hdec | hpk | hadd | hneg | hzero | padd | pneg | pzero
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := Fn
  funArity := fun
    | .henc | .hdec | .hadd | .padd => 2 | .hpk | .hneg | .pneg => 1 | .hzero | .pzero => 0
  funName := fun
    | .henc => "henc" | .hdec => "hdec" | .hpk => "hpk" | .hadd => "hadd" | .hneg => "hneg"
    | .hzero => "hzero" | .padd => "padd" | .pneg => "pneg" | .pzero => "pzero"
  funSymbols := [.henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero]

def syms : Symbols sig :=
  ⟨.henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero, by decide, by decide⟩

abbrev T : Type := GTerm sig

def nf (t : T) : T := norm (perSymbol syms).top t

def m₁ : T := .fresh 0
def m₂ : T := .fresh 1
def k : T := .fresh 2
def k' : T := .fresh 3
def enc (m key : T) : T := .func Fn.henc [m, .func Fn.hpk [key]]
def hadd (a b : T) : T := .func Fn.hadd [a, b]
def hneg (a : T) : T := .func Fn.hneg [a]
def padd (a b : T) : T := .func Fn.padd [a, b]
def pneg (a : T) : T := .func Fn.pneg [a]
def hzero : T := .func Fn.hzero []
def pzero : T := .func Fn.pzero []

/-- Two ciphertexts under one key add up to one. -/
example : nf (hadd (enc m₁ k) (enc m₂ k)) = nf (enc (padd m₁ m₂) k) := by decide +kernel

/-- Under two keys, they stay two. -/
example : nf (hadd (enc m₁ k) (enc m₂ k')) ≠ nf (enc (padd m₁ m₂) k) := by decide +kernel

/-- A ciphertext's inverse is the ciphertext of the plaintext's, and cancels it. -/
example : nf (hneg (enc m₁ k)) = enc (pneg m₁) k := by decide +kernel
example : nf (hadd (enc m₁ k) (hneg (enc m₁ k))) = hzero := by decide +kernel

/-- The ciphertext of `pzero` is `hzero`, which decrypts to `pzero`. -/
example : nf (enc pzero k) = hzero := by decide +kernel
example : nf (.func Fn.hdec [hzero, k]) = pzero := by decide +kernel

/-- The difference of two ballots under one key decrypts to the difference of the votes. -/
example : nf (.func Fn.hdec [hadd (enc m₁ k) (hneg (enc m₂ k)), k]) = nf (padd m₁ (pneg m₂)) := by
  decide +kernel

end Check

end Tamalean.Test.Theories.HEncGroup
