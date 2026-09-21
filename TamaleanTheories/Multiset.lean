import TamaleanCore.Theory

open TamaleanCore

/-!
# The multiset theory

One associative-commutative symbol `mun`: the engine's AC carrier `GTheory.ofACSpec`
at the one-AC-symbol spec `AC.acSpec₁ mun`.
-/

namespace TamaleanTheories.Multiset

/-- **The multiset theory**: one associative-commutative symbol `mun`. -/
def theory (Sig : GProtocolSignature) (mun : Sig.FunSym) : GTheory Sig :=
  GTheory.ofACSpec (AC.acSpec₁ mun)

end TamaleanTheories.Multiset
