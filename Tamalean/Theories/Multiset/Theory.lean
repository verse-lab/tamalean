module

public import Tamalean.Core.Theory.TheorySound
public import Tamalean.Core.Normalized.ModuloTheorySound

@[expose] public section

open Tamalean.Core

/-!
# The multiset theory

One associative-commutative symbol `mun`: the engine's AC carrier `GTheory.ofACSpec`
at the one-AC-symbol spec `AC.acSpec₁ mun`.
-/

namespace Tamalean.Theories.Multiset

/-- **The multiset theory**: one associative-commutative symbol `mun`. -/
def theory (Sig : GProtocolSignature) (mun : Sig.FunSym) : GTheory Sig :=
  GTheory.ofACSpec (AC.acSpec₁ mun)

end Tamalean.Theories.Multiset
