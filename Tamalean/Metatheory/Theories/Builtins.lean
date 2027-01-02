module

public import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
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
/-- **Additive Diffie–Hellman's table parts**: its table is one theory, a ring acting on a group
merged over its powers, checked here once, and every entry keeps every closed property. -/
instance DHModule.tableParts : TableParts Spec.Theories.DHModule.theory where
  parts := [⟨[add.sym, neg.sym, zero.sym, mult.sym, one.sym, exp.sym, neutral.sym, gmult.sym],
    some (.ringAction add.sym neg.sym zero.sym mult.sym one.sym exp.sym neutral.sym gmult.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

instance AdditiveHomomorphicEncryption.normalized :
    NormalizedEquationalTheory Engine.Theories.AdditiveHomomorphicEncryption.Symbols :=
  .ofSymbolNormalizer AdditiveHomomorphicEncryption.laws

open Spec.Theories.AdditiveHomomorphicEncryption in
/-- **Additively homomorphic encryption's table parts**: it has no criteria package of its own,
and its table is one theory, the ciphertexts' group whose atoms `henc` merge over the plaintexts'
group, with decryption over it, checked here once. -/
instance AdditiveHomomorphicEncryption.tableParts :
    TableParts Spec.Theories.AdditiveHomomorphicEncryption.theory where
  parts := [⟨[henc.sym, hdec.sym, hpk.sym, hadd.sym, hneg.sym, hzero.sym, padd.sym, pneg.sym,
    pzero.sym], some (.merged hadd.sym hneg.sym hzero.sym henc.sym padd.sym pneg.sym pzero.sym 2 0
      (some hdec.sym))⟩]
  keeps := false
  ok := by decide +kernel
  table_symbolsIn _ := rfl

instance Xor.normalized : NormalizedEquationalTheory Engine.Theories.Xor.Symbols :=
  .ofSymbolNormalizer fun S => Xor.laws S.xor S.zero

instance Multiset.normalized : NormalizedEquationalTheory Engine.Theories.Multiset.Symbols :=
  .ofSymbolNormalizer fun S => Multiset.laws S.mun

end Tamalean.Metatheory.Theories
