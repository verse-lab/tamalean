module

public import Tamalean.Spec.Model.Theories.Xor
public import Tamalean.Examples.HEncMonoid.Theory

/-!
# The values of the tests' theories in the specification

A test that supplies a theory to a model (`with_theories`) gives the model the theory's value
here, next to the theory's `Symbols` structure: the models' statements read only the
specification and this file, which imports only the specification.  A union's value is its
parts'.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories

open GTermPattern (x y z)

/-- The sum (`PerSymbolNonCancelling.lean`): `msum`, associative and commutative, and `tag`. -/
def PerSymbolNonCancelling.MSum.theory {Sig : GProtocolSignature} (msum tag : Sig.FunSym) :
    Theory Sig where
  symbols := [msum, tag]
  equations := Spec.Theories.AC.equations msum

/-- Xor as a table (`SumXor.lean`): the specification's xor. -/
def SumXor.XorT.theory {Sig : GProtocolSignature} (xx zz : Sig.FunSym) : Theory Sig :=
  Spec.Theories.Xor.theory xx zz

/-- The sum next to xor. -/
def SumXor.theory {Sig : GProtocolSignature} (msum tag xx zz : Sig.FunSym) : Theory Sig where
  symbols := [msum, tag, xx, zz]
  equations := (PerSymbolNonCancelling.MSum.theory msum tag).equations ++
    (SumXor.XorT.theory xx zz).equations

/-- An abelian group as a table (`SumGroup.lean`): AC for the product, the unit law and the
inverse law. -/
def SumGroup.GrpT.theory {Sig : GProtocolSignature} (gm gi gu : Sig.FunSym) : Theory Sig where
  symbols := [gm, gi, gu]
  equations := Spec.Theories.AC.equations gm ++
    [(.func gm [x, .func gu []], x), (.func gm [x, .func gi [x]], .func gu [])]

/-- The sum next to the group. -/
def SumGroup.theory {Sig : GProtocolSignature} (msum tag gm gi gu : Sig.FunSym) : Theory Sig where
  symbols := [msum, tag, gm, gi, gu]
  equations := (PerSymbolNonCancelling.MSum.theory msum tag).equations ++
    (SumGroup.GrpT.theory gm gi gu).equations

/-- The sum next to the homomorphic tally (`SumTally.lean`, `HEnc.theory`). -/
def SumTally.theory {Sig : GProtocolSignature}
    (msum tag henc hdec pk hadd hunit padd pzero : Sig.FunSym) : Theory Sig where
  symbols := [msum, tag, henc, hdec, pk, hadd, hunit, padd, pzero]
  equations := (PerSymbolNonCancelling.MSum.theory msum tag).equations ++
    (Examples.HEncMonoid.HEnc.theory henc hdec pk hadd hunit padd pzero).equations

/-- The sum next to a homomorphism over groups (`SumHom.lean`): AC for `msum`, `hadd` and `padd`,
`hzero` the unit of `hadd`, the linear equation, and the group laws of `padd`. -/
def SumHom.theory {Sig : GProtocolSignature}
    (msum tag henc hadd hzero padd pneg pzero : Sig.FunSym) : Theory Sig where
  symbols := [msum, tag, henc, hadd, hzero, padd, pneg, pzero]
  equations := Spec.Theories.AC.equations msum ++ Spec.Theories.AC.equations hadd ++
    Spec.Theories.AC.equations padd ++
    [(.func hadd [x, .func hzero []], x),
      (.func hadd [.func henc [x, z], .func henc [y, z]], .func henc [.func padd [x, y], z]),
      (.func padd [x, .func pzero []], x),
      (.func padd [x, .func pneg [x]], .func pzero [])]

/-- Homomorphic encryption over groups (`HEncGroup.lean`): AC for `padd` and `hadd` and six
equations. -/
def HEncGroup.theory {Sig : GProtocolSignature}
    (henc hdec hpk hadd hneg hzero padd pneg pzero : Sig.FunSym) : Theory Sig where
  symbols := [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero]
  equations := Spec.Theories.AC.equations padd ++ Spec.Theories.AC.equations hadd ++
    [(.func padd [x, .func pzero []], x),
      (.func padd [x, .func pneg [x]], .func pzero []),
      (.func hadd [x, .func hzero []], x),
      (.func hadd [x, .func hneg [x]], .func hzero []),
      (.func hadd [.func henc [x, z], .func henc [y, z]], .func henc [.func padd [x, y], z]),
      (.func hdec [.func henc [x, .func hpk [y]], y], x)]

end Tamalean.Test.Theories
