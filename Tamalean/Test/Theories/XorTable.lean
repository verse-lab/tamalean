module

public import Tamalean.Metatheory.Theories.Xor.PerSymbol

/-!
# xor, as a theory a model supplies

xor's two symbols as a theory for `with_theories`: its equations are the specification's
(`Spec.Theories.Xor`), its normalizer xor's table (`Theories.Xor.perSymbol`), where `xx` is
associative and commutative with the unit `zz` and two equal atoms cancel.  A model over it has no
builtin; the search splits a sum at `xx` on its table (`PerSymbol.acTable?`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.XorTable

/-- The two symbols and their arities. -/
structure Symbols (TSig : GTermSignature) where
  /-- exclusive or, binary -/
  xx : TSig.FunSym
  /-- its unit, 0-ary -/
  zz : TSig.FunSym
  /-- the arity per symbol -/
  arities : [xx, zz].map TSig.funArity = [2, 0]

/-- **The theory**: xor's equations, as the specification states them. -/
instance theory : EquationalTheory Symbols where
  symbols S := [S.xx, S.zz]
  equations S := EquationalTheory.equations (⟨S.xx, S.zz, S.arities⟩ : Spec.Theories.Xor.Symbols _)

/-- The theory with xor's table for its normalizer. -/
instance normalized : Tamalean.Metatheory.Theories.NormalizedEquationalTheory Symbols :=
  Tamalean.Metatheory.Theories.NormalizedEquationalTheory.ofPerSymbol
    (fun S => Tamalean.Metatheory.Theories.Xor.perSymbol S.xx S.zz)
    (fun S => Tamalean.Engine.Theories.Xor.xorRules S.xx S.zz)
    (fun S => Tamalean.Metatheory.Theories.Xor.laws S.xx S.zz)

end Tamalean.Test.Theories.XorTable
