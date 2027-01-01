module

public import Tamalean.Metatheory.Theories.Builtins

/-!
# The criteria xor enables

xor states its criteria through its table's parts (`TableParts`): its table is one theory, xor's
cancelling entry with its unit, which gets xor's slice (`Xor.slice`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine SymbolNormalizer Spec.Theories.Xor

/-- **xor's table parts**: one theory, xor's cancelling entry with its unit. -/
instance tableParts : TableParts Spec.Theories.Xor.theory where
  parts := [⟨[xor.sym, zero.sym], some (.cancelling xor.sym zero.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn ι := by
    have hne : (TheoryImpl.symbolsIn (T := Spec.Theories.Xor.theory) ι).xor ≠
        (TheoryImpl.symbolsIn (T := Spec.Theories.Xor.theory) ι).zero := fun h =>
      absurd (TableParts.fn_injective ι h) (by decide)
    have hne₀ : (TheoryImpl.symbolsIn (T := Spec.Theories.Xor.theory)
          (TableParts.self Spec.Theories.Xor.theory.decls)).xor ≠
        (TheoryImpl.symbolsIn (T := Spec.Theories.Xor.theory)
          (TableParts.self Spec.Theories.Xor.theory.decls)).zero := by decide
    show Engine.Theories.Xor.perSymbol _ _ = rename _ _ (Engine.Theories.Xor.perSymbol _ _)
    simp only [Engine.Theories.Xor.perSymbol, rename, hne, hne₀, ↓reduceIte, List.map_cons,
      List.map_nil]
    rfl

end Tamalean.Metatheory.Theories.Xor
