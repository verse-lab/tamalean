module

public import Tamalean.Metatheory.Theories.Builtins

/-!
# Additively homomorphic encryption over groups, as a theory a model supplies

The builtin `additive-homomorphic-encryption`'s theory as a theory of its own (`theory`), over the
builtin's symbols, table and laws (`Metatheory.Theories.AdditiveHomomorphicEncryption`), so that a
model may supply it (`with_theories`), as the tests of a theory a model supplies do.  The table's
normal forms are checked here by the kernel.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.HEncGroup

open Tamalean.Engine.Normalization

/-- The builtin's nine symbols. -/
abbrev Symbols := Engine.Theories.AdditiveHomomorphicEncryption.Symbols

/-- **The theory**: the builtin's, as a theory of its own. -/
def theory : Theory := Spec.Theories.AdditiveHomomorphicEncryption.theory

/-- In a model with the theory, its nine declarations. -/
instance impl : TheoryImpl theory Symbols :=
  inferInstanceAs (TheoryImpl Spec.Theories.AdditiveHomomorphicEncryption.theory Symbols)

open Spec.Theories.AdditiveHomomorphicEncryption in
/-- **The theory's table parts, decided once**: one theory, a group whose atoms merge with
decryption over it. -/
instance tableParts : Theories.TableParts theory where
  parts := [⟨[henc.sym, pzero.sym, hzero.sym, hdec.sym, hpk.sym, hadd.sym, hneg.sym, padd.sym,
    pneg.sym], some (.merged hadd.sym hneg.sym hzero.sym henc.sym padd.sym pneg.sym pzero.sym 2 0
      (some hdec.sym))⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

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

def nf (t : T) : T :=
  norm (Metatheory.Theories.AdditiveHomomorphicEncryption.perSymbol syms).top t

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
