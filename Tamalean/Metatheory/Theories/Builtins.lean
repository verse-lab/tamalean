module

public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer

/-!
# The builtins' theories with their tables

Each equational builtin is a `NormalizedEquationalTheory`, as a theory a model supplies is: its
table and the table's laws.  A model over any of them runs its table's rewrite theory, which the
frontend reads through this instance.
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

instance Multiset.normalized : NormalizedEquationalTheory Engine.Theories.Multiset.Symbols :=
  .ofSymbolNormalizer fun S => Multiset.laws S.mun

end Tamalean.Metatheory.Theories
