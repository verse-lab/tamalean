module

public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union

/-!
# xor as a table

The xor builtin's theory with its table (`perSymbol`) as its normalizer: the theory a model unites
with the tables of the theories it supplies (`SymbolNormalizerTheory.Union`).  A model over xor
alone keeps the engine's normalizer (`rtheory`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories.Xor

/-- **xor's theory with its table as its normalizer.** -/
instance normalized : NormalizedEquationalTheory Tamalean.Engine.Theories.Xor.Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer (Symbols := Tamalean.Engine.Theories.Xor.Symbols)
    fun S => laws S.xor S.zero

instance symbolNormalizerTheory : SymbolNormalizerTheory Tamalean.Engine.Theories.Xor.Symbols :=
  SymbolNormalizerTheory.ofSymbolNormalizer (Symbols := Tamalean.Engine.Theories.Xor.Symbols)
    fun S => laws S.xor S.zero

end Tamalean.Metatheory.Theories.Xor
