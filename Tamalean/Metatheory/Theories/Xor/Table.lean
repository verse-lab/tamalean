module

public import Tamalean.Metatheory.Theories.Xor.PerSymbol
public import Tamalean.Metatheory.Theories.PerSymbol.Union

/-!
# xor as a table

The xor builtin's theory with its table (`perSymbol`) as its normalizer: the theory a model unites
with the tables of the theories it supplies (`PerSymbolTheory.Union`).  A model over xor alone
keeps the engine's normalizer (`rtheory`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories.Xor

/-- **xor's theory with its table as its normalizer.** -/
instance normalized : NormalizedEquationalTheory Tamalean.Engine.Theories.Xor.Symbols :=
  NormalizedEquationalTheory.ofPerSymbol (Symbols := Tamalean.Engine.Theories.Xor.Symbols)
    (fun S => perSymbol S.xor S.zero) (fun S => xorRules S.xor S.zero) fun S => laws S.xor S.zero

instance perSymbolTheory : PerSymbolTheory Tamalean.Engine.Theories.Xor.Symbols :=
  PerSymbolTheory.ofPerSymbol (Symbols := Tamalean.Engine.Theories.Xor.Symbols)
    (fun S => perSymbol S.xor S.zero) (fun S => xorRules S.xor S.zero) fun S => laws S.xor S.zero

end Tamalean.Metatheory.Theories.Xor
