module

public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer

/-!
# The builtins' theories with their tables

Each equational builtin is a `NormalizedEquationalTheory`, as a theory a model supplies is: its
table and the table's laws.  A model over the module runs its table's rewrite theory, as one over
a supplied theory does; one over another builtin alone still runs the builtin's own rewrite theory
(`DHGroup.rtheory`, …), which the frontend names.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories
open SymbolNormalizer

instance DHGroup.normalized : NormalizedEquationalTheory Engine.Theories.DHGroup.Symbols :=
  .ofSymbolNormalizer DHGroup.laws

instance DHModule.normalized : NormalizedEquationalTheory Engine.Theories.DHModule.Symbols :=
  .ofSymbolNormalizer DHModule.laws

instance Xor.normalized : NormalizedEquationalTheory Engine.Theories.Xor.Symbols :=
  .ofSymbolNormalizer fun S => Xor.laws S.xor S.zero

/-- `mun` is a union, whose multiset facts the leaf tactics read. -/
instance Multiset.normalized : NormalizedEquationalTheory Engine.Theories.Multiset.Symbols :=
  { NormalizedEquationalTheory.ofSymbolNormalizer fun S => Multiset.laws S.mun with
    leafUnion? S := some S.mun
    leafUnion_unionAt S _ h := by
      cases h
      exact unionAt_acOnly _ (Multiset.lookup_mun _) }

end Tamalean.Metatheory.Theories
