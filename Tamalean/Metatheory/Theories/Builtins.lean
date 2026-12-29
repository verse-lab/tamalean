module

public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts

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

open Spec.Theories.DHModule in
/-- **The module's table parts**: the module has no criteria package of its own, and its table is
one theory whose entries are no primitives of it (`gmult`'s), so a model over it gets the exempt
slice. -/
instance DHModule.tableParts : TableParts Spec.Theories.DHModule.theory where
  parts := [⟨[add.sym, neg.sym, zero.sym, mult.sym, one.sym, exp.sym, neutral.sym, gmult.sym],
    none⟩]
  keeps := false
  ok := by decide +kernel
  table_symbolsIn _ := rfl

instance Xor.normalized : NormalizedEquationalTheory Engine.Theories.Xor.Symbols :=
  .ofSymbolNormalizer fun S => Xor.laws S.xor S.zero

instance Multiset.normalized : NormalizedEquationalTheory Engine.Theories.Multiset.Symbols :=
  .ofSymbolNormalizer fun S => Multiset.laws S.mun

end Tamalean.Metatheory.Theories
