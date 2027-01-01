module

public import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Multiset.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union

/-!
# The builtins' theories with their tables

Each equational builtin is a `NormalizedEquationalTheory`, as a theory a model supplies is: its
table and the table's laws.  A model over any of them runs its table's rewrite theory, which the
frontend reads through this instance.  The kernel's check accepts the tables of xor and of multiset
union for their equations (`TableChecked`); Diffie–Hellman's equations are not those its table
stands for.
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
/-- **The module's table parts**: its table is one theory whose entries are no primitives of it
(`gmult`'s), so a model over it that fails the check of the criteria the module enables
(`DHModule.criteria`) gets the exempt slice. -/
instance DHModule.tableParts : TableParts Spec.Theories.DHModule.theory where
  parts := [⟨[add.sym, neg.sym, zero.sym, mult.sym, one.sym, exp.sym, neutral.sym, gmult.sym],
    none⟩]
  keeps := false
  ok := by decide +kernel
  table_symbolsIn _ := rfl

instance AdditiveHomomorphicEncryption.normalized :
    NormalizedEquationalTheory Engine.Theories.AdditiveHomomorphicEncryption.Symbols :=
  .ofSymbolNormalizer AdditiveHomomorphicEncryption.laws

open Spec.Theories.AdditiveHomomorphicEncryption in
/-- **Additively homomorphic encryption's table parts**: it has no criteria package of its own,
and its table is one theory whose entries are no primitives of it (`hdec`'s, `hadd`'s and
`hneg`'s), so a model over it gets the exempt slice. -/
instance AdditiveHomomorphicEncryption.tableParts :
    TableParts Spec.Theories.AdditiveHomomorphicEncryption.theory where
  parts := [⟨[henc.sym, hdec.sym, hpk.sym, hadd.sym, hneg.sym, hzero.sym, padd.sym, pneg.sym,
    pzero.sym], none⟩]
  keeps := false
  ok := by decide +kernel
  table_symbolsIn _ := rfl

instance Xor.normalized : NormalizedEquationalTheory Engine.Theories.Xor.Symbols :=
  .ofSymbolNormalizer fun S => Xor.laws S.xor S.zero

instance Multiset.normalized : NormalizedEquationalTheory Engine.Theories.Multiset.Symbols :=
  .ofSymbolNormalizer fun S => Multiset.laws S.mun

open Tamalean.Engine Tamalean.Metatheory NormalizedEquationalTheory in
instance Xor.tableChecked : TableChecked Engine.Theories.Xor.Symbols where
  ok S := by
    have hxz : S.xor ≠ S.zero := fun h => by have := S.arities; simp [h] at this; omega
    simp only [tableOkB, table, Engine.Theories.Xor.perSymbol, hxz, ite_false, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp [recognizedB, keptAt, SymbolNormalizer.lookup, hxz, SymbolNormalizer.acSpec,
        SymbolNormalizer.acDecls, SymbolNorm.isAC, SymbolNormalizer.equations,
        SymbolNorm.equations, AC.ACSpec.equations, AC.SpineDecl.equations,
        EquationalTheory.equations, Tamalean.Spec.Theories.AC.equations, Spine.swapEq,
        Engine.Theories.Xor.eqsWithoutAC, SymbolNorm.unitEquation, MergeForm.equation]

open Tamalean.Engine Tamalean.Metatheory NormalizedEquationalTheory in
instance Multiset.tableChecked : TableChecked Engine.Theories.Multiset.Symbols where
  ok S := by
    simp [tableOkB, table, Multiset.perSymbol, recognizedB, SymbolNormalizer.acSpec,
      SymbolNormalizer.acDecls, SymbolNorm.isAC, SymbolNormalizer.equations, SymbolNorm.equations,
      AC.ACSpec.equations, AC.SpineDecl.equations, EquationalTheory.equations,
      Tamalean.Spec.Theories.AC.equations, Spine.swapEq]

end Tamalean.Metatheory.Theories
