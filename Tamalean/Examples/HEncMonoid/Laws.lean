module

public import Tamalean.Examples.HEncMonoid.Normalize
public import Tamalean.Metatheory.Theories.PerSymbol.Extracting

/-!
# The laws of homomorphic encryption's normalizer

The table is made of the builder's primitives only, so its laws are `Laws.ofShapes`
(`per_symbol_laws`): the theory's equations are AC for `padd` and `hadd` and the four the table
stands for, and each primitive's facts are memberships in the table.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Metatheory.Theories.PerSymbol

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- **The normalizer's laws**, from which `NormalizedEquationalTheory.ofPerSymbol` derives the
rest. -/
theorem laws : Laws (perSymbol S) (EquationalTheory.equations S) (perSymbol S).equations := by
  per_symbol_laws [rules, perSymbol]

end Tamalean.Examples.HEncMonoid.HEnc
