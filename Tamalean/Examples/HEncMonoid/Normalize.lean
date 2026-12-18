module

public import Tamalean.Examples.HEncMonoid.Theory

/-!
# The normalizer of homomorphic encryption, described per symbol

`perSymbol S` says how normalization treats each of the seven symbols:

* `henc`, `pk`, `hunit`, `pzero` are kept: nothing rewrites them on normal arguments.  A ciphertext
  under the plaintext `pzero` stays: `henc(pzero, k)` is not `hunit`;
* `padd` is associative and commutative with the unit `pzero`: the sorted atoms of both arguments;
* `hadd` is associative and commutative with the unit `hunit`, and two ciphertexts under one key
  merge into one, under that key, of the sum of their plaintexts (`encMerge`);
* `hdec` has a rule at the root (`hdecRule`): `hdec(henc(m, pk(s)), s)` is `m`.

The engine's `PerSymbol.top` is the normalizing constructor.  Structural recursion only, so the
kernel evaluates it under `decide`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature}

/-- `(m, k)` for a ciphertext `henc(m, k)`. -/
def asEnc (henc : TSig.FunSym) : GTerm TSig → Option (GTerm TSig × GTerm TSig)
  | .func f [m, k] => if f = henc then some (m, k) else none
  | _ => none

/-- **Adding ciphertexts**: a ciphertext's key is its key; two ciphertexts under one key merge
into one under that key, whose plaintext is the sum of theirs. -/
def encMerge (S : Symbols TSig) : Merge TSig where
  key t := (asEnc S.henc t).map (·.2)
  combine g f :=
    match asEnc S.henc g, asEnc S.henc f with
    | some (m, k), some (m', _) => some (.func S.henc [mulN S.padd S.pzero m m', k])
    | _, _ => none

/-- **Decryption**: `m` for `henc(m, pk(s))` and the key `s`. -/
def hdecRule (S : Symbols TSig) : List (GTerm TSig) → Option (GTerm TSig)
  | [c, s] =>
      match asEnc S.henc c with
      | some (m, k) => if k = .func S.pk [s] then some m else none
      | none => none
  | _ => none

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.henc, .kept), (S.hdec, .root (hdecRule S)), (S.pk, .kept),
    (S.padd, .ac S.pzero none), (S.pzero, .kept), (S.hadd, .ac S.hunit (some (encMerge S))),
    (S.hunit, .kept)]
  nodup := ((List.perm_append_comm (l₁ := [S.hadd, S.hunit]) (l₂ := [S.padd, S.pzero])).cons _
    |>.cons _ |>.cons _).nodup_iff.mp S.distinct

end Tamalean.Examples.HEncMonoid.HEnc
