module

public import Tamalean.Examples.HEncMonoid.Normalize
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Extracting

/-!
# The laws of homomorphic encryption's normalizer

The table is made of the builder's primitives only, so its laws are
`LawfulSymbolNormalizer.ofShapes` (`symbol_normalizer_laws`): the theory's equations are AC for
`padd` and `hadd` and the four the table stands for, and each primitive's facts are memberships in
the table.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- **The normalizer's laws**, from which `NormalizedEquationalTheory.ofSymbolNormalizer` derives
the rest. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [rules, perSymbol]

end Tamalean.Examples.HEncMonoid.HEnc
