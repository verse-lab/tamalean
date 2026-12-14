module

public import Tamalean.Spec.Syntax.Equations

/-!
# The equations of an associative and commutative symbol

`AC.equations f`: the equations that make the binary symbol `f` associative and commutative.  A
theory lists them for each of its associative and commutative symbols, for instance
`AC.equations S.mult`.
-/

@[expose] public section

namespace Tamalean.Core.AC

open Tamalean.Core.Normalization Tamalean.Core.Normalization.Equations

/-- The equations that make `f` associative and commutative:
`f(f(x, y), z) = f(f(x, z), y)` and `f(x, y) = f(y, x)`.

With them `f` is associative and commutative (`AC.assoc`, `AC.comm`), and they prove exactly
the equalities that associativity and commutativity prove (`AC.equationalEq_iff`), in
`Tamalean/Spec/Syntax/Proofs/Theories/AC.lean`.  The first equation is associativity in the form
that the engine's normalizers are proved against. -/
def equations {TSig : GTermSignature} (f : TSig.FunSym) : Equations TSig :=
  [ (.func f [.func f [x, y], z], .func f [.func f [x, z], y]),
    (.func f [x, y], .func f [y, x]) ]

/-- The usual equations of an associative and commutative `f`: `f(f(x, y), z) = f(x, f(y, z))`
and `f(x, y) = f(y, x)`.  `AC.equations f` proves exactly what they prove
(`AC.equationalEq_iff`). -/
def assocCommEquations {TSig : GTermSignature} (f : TSig.FunSym) : Equations TSig :=
  [ (.func f [.func f [x, y], z], .func f [x, .func f [y, z]]),
    (.func f [x, y], .func f [y, x]) ]

end Tamalean.Core.AC
