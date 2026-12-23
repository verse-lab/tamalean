module

public import Tamalean.Spec.Model.Theory

/-!
# Pairing

Pairing as a builtin: its equations (`Theories.Pairing.equations`) and its theory
(`Theories.Pairing.theory`).  Tamarin has no `pairing` to name in `builtins:`; every
signature starts from it.  Here a model names it like any other builtin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Pairing

open GTermPattern (x y)

/-- The equations of the pair `pair` and its projections `fst` and `snd`: `fst(<x, y>) = x` and
`snd(<x, y>) = y`. -/
def equations {TSig : GTermSignature} (pair fst snd : TSig.FunSym) : Equations TSig :=
  [ -- fst(<x, y>) = x
    (.func fst [.func pair [x, y]], x),
    -- snd(<x, y>) = y
    (.func snd [.func pair [x, y]], y) ]

/-- **Pairing**: the pair `<a, b>` (`pair`, binary), its projections (`fst`, `snd`, unary), their
equations, and no attacker rule. -/
def theory {Sig : GProtocolSignature} (pair fst snd : Sig.FunSym) : Theory Sig where
  symbols := [pair, fst, snd]
  equations := equations pair fst snd

end Tamalean.Spec.Theories.Pairing
