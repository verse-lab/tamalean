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

open Tamalean.Core.Normalization

/-- The equations that make `f` associative and commutative:
`f(f(x, y), z) = f(f(x, z), y)` and `f(x, y) = f(y, x)`.

With them `f` is associative and commutative (`AC.assoc`, `AC.comm`), and they prove exactly
the equalities that associativity and commutativity prove (`AC.equationalEq_iff`), in
`Tamalean/Spec/Syntax/Proofs/Theories/AC.lean`.  The first equation is associativity in the form
that the engine's normalizers are proved against. -/
def equations {TSig : GTermSignature} (f : TSig.FunSym) : Equations TSig :=
  [ (.func f [.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
      .func f [.func f [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩]),
    (.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩]) ]

end Tamalean.Core.AC
