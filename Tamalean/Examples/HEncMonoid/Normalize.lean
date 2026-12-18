module

public import Tamalean.Examples.HEncMonoid.Theory

/-!
# The normalizer of homomorphic encryption

One bottom-up normalizing constructor, `top`, for the whole theory (`HEnc.theory`).  At a binary
node whose arguments are already normal:

* `padd(a, b)`: the sorted atoms of both arguments, `pzero` dropped (the DH monoid's `mulN` at
  `(padd, pzero)`);
* `hadd(a, b)` (`haddTop`): the factors of both arguments (`xflat` at `(hadd, hunit)`), where a
  ciphertext is merged with one under the same key by adding the plaintexts (`ins`), sorted and
  written back (`hunit` when there is none);
* `hdec(c, s)` (`hdecTop`): `m` when `c` is `henc(m, pk(s))`, else `hdec(c, s)` stays.

`henc` and `pk` are left as they are: nothing rewrites them on normal arguments.  A ciphertext
under the plaintext `pzero` stays: `henc(pzero, k)` is not `hunit`.

So a normal form at `hadd` is a sorted comb of factors, each a ciphertext or a term headed by none
of `hadd` and `hunit`, with no two ciphertexts under one key.  Structural recursion only (`xflat`,
`List.foldr`, `ins`, `insertAll`, `norm`), so the kernel evaluates `heNorm` under `decide`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Sorted Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature}

/-- `(m, k)` for a ciphertext `henc(m, k)`. -/
def asEnc (henc : TSig.FunSym) : GTerm TSig → Option (GTerm TSig × GTerm TSig)
  | .func f [m, k] => if f = henc then some (m, k) else none
  | _ => none

/-- Two ciphertexts `henc(m, k)` and `henc(m', k)` under one key, merged into
`henc(padd(m, m'), k)`. -/
def merge (S : Symbols TSig) (g f : GTerm TSig) : Option (GTerm TSig) :=
  match asEnc S.henc g, asEnc S.henc f with
  | some (m, k), some (m', k') =>
      if k = k' then some (.func S.henc [mulN S.padd S.pzero m m', k]) else none
  | _, _ => none

/-- **Insert a factor** into a list of factors: merged into the first ciphertext under its key,
appended when there is none. -/
def ins (S : Symbols TSig) (f : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [f]
  | g :: gs =>
      match merge S g f with
      | some h => h :: gs
      | none => g :: ins S f gs

/-- **The sum of ciphertexts**: the factors of `b` inserted into those of `a`, sorted and written
back. -/
def haddTop (S : Symbols TSig) (a b : GTerm TSig) : GTerm TSig :=
  encode S.hadd S.hunit
    (insertAll ((xflat S.hadd S.hunit b).foldr (ins S) (xflat S.hadd S.hunit a)) [])

/-- **Decryption**: `m` for `henc(m, pk(s))` and the key `s`, else stuck. -/
def hdecTop (S : Symbols TSig) (c s : GTerm TSig) : GTerm TSig :=
  match asEnc S.henc c with
  | some (m, k) => if k = .func S.pk [s] then m else .func S.hdec [c, s]
  | none => .func S.hdec [c, s]

/-- **The normalizing constructor.** -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a, b] =>
      if f = S.padd then mulN S.padd S.pzero a b
      else if f = S.hadd then haddTop S a b
      else if f = S.hdec then hdecTop S a b
      else .func f [a, b]
  | _ => .func f args

/-- **The normalizer.** -/
def heNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-- Argument-wise heads: everything but the seven symbols. -/
@[noinline] def opaqueGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.henc) && !decide (f = S.hdec) && !decide (f = S.pk) && !decide (f = S.hadd) &&
    !decide (f = S.hunit) && !decide (f = S.padd) && !decide (f = S.pzero)

/-- Shape-preserving heads: everything but `padd`, `hadd` and `hdec`. -/
@[noinline] def shapeGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.padd) && !decide (f = S.hadd) && !decide (f = S.hdec)

/-- Heads kept: `henc` and `pk`, at which the theory only normalizes the arguments. -/
@[noinline] def keepGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  decide (f = S.henc) || decide (f = S.pk)

theorem padd_ne_hadd (S : Symbols TSig) : S.padd ≠ S.hadd := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact fun e => h.2.2.2.1.2.1 e.symm

/-- AC for `padd` and `hadd`, as the engine's AC declarations. -/
def acSpec (S : Symbols TSig) : AC.ACSpec TSig where
  decls := [⟨S.padd⟩, ⟨S.hadd⟩]
  decls_nodup := by simpa using padd_ne_hadd S

/-- The theory's equations in the form of the engine's AC declarations. -/
theorem eqs_eq (S : Symbols TSig) :
    EquationalTheory.equations S = (acSpec S).equations ++ rules S := rfl

end Tamalean.Examples.HEncMonoid.HEnc
