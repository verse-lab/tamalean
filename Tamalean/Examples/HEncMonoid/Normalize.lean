module

public import Tamalean
public import Tamalean.Examples.HEncMonoid.Theory

/-!
# The normalizer of homomorphic encryption, described per symbol

`perSymbol S` says how normalization treats each of the seven symbols, by the builder's primitives:

    henc, pk, hunit, pzero: kept
    padd: ac pzero
    hadd: ac hunit, linear henc 0 padd  hadd(henc(x, k), henc(y, k)) ⇒ henc(padd(x, y), k)
    hdec: rule                         hdec(henc(x, pk(y)), y) ⇒ x

A ciphertext under the plaintext `pzero` stays: `henc(pzero, k)` is not `hunit`.  The engine's
`PerSymbol.top` is the normalizing constructor.  Structural recursion only, so the kernel evaluates
it under `decide`.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Examples.HEncMonoid.HEnc

open GTermPattern (x y)

variable {TSig : GTermSignature}

/-- The theory over its symbols, for the engine: `theory` at them (`rfl`). -/
instance equationalTheory : EquationalTheory Symbols where
  symbols S := [S.henc, S.hdec, S.pk, S.hadd, S.hunit, S.padd, S.pzero]
  equations S := HEnc.equations S.henc S.hdec S.pk S.hadd S.hunit S.padd S.pzero

/-- **The normalizer, per symbol.** -/
def perSymbol (S : Symbols TSig) : PerSymbol TSig where
  entries := [(S.henc, .kept),
    (S.hdec, .root (.rules [(.func S.hdec [.func S.henc [x, .func S.pk [y]], y], x)])),
    (S.pk, .kept), (S.hadd, .ac S.hunit (some (.linear S.henc 2 0 S.padd none))), (S.hunit, .kept),
    (S.padd, .ac S.pzero none), (S.pzero, .kept)]
  nodup := S.distinct

end Tamalean.Examples.HEncMonoid.HEnc
