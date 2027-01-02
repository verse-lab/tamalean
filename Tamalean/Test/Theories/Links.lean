module

public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.Theories.DHGroup.SymbolNormalizer
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union
public import Tamalean.Metatheory.Theory.ACComposable

/-!
# The equational builtins' links to their normalizers, on hand-written models

For Diffie–Hellman, its additive form and multiset, each next to pairing: the builtin is the
model's one base theory, its symbols in the model are its implementation's
(`TheoryImpl.symbolsIn`), and the normalizer at them, under pairing's destructor equations, is a
lawful carrier of the model's equations (`SplitAttacker.isNormalizingFor_equations`, from
`NormalizedEquationalTheory.equationalEq_builtin_equations`).

Diffie–Hellman and xor together, next to pairing, are two base theories, linked one by one
(`SplitAttacker.equationalEq_baseEquations_of_forall₂`); their list (`TheoryList`) is the one theory
whose normalizer is the model's (`TheoryList.equationalEq_equations`).
-/

@[expose] public section

namespace Tamalean.Test.Theories.Links

open Tamalean.Metatheory Tamalean.Engine Tamalean.Spec
open GTermPattern (x y)

/-- Pairing's destructor equations in a model with pairing. -/
@[reducible] def pairing (theories : List Theory) (h : Theories.Pairing.theory ∈ theories) :
    List (GRewriteRule (Model.sig theories FASig.none).toGTermSignature) :=
  let ρ := (Theory.embed FASig.none h).fn
  [{ head := ρ Theories.Pairing.fst.sym, args := [.func (ρ Theories.Pairing.pair.sym) [x, y]],
      rhs := x },
    { head := ρ Theories.Pairing.snd.sym, args := [.func (ρ Theories.Pairing.pair.sym) [x, y]],
      rhs := y }]

/-! ## Diffie–Hellman -/

namespace DH

def theories : List Theory := [Theories.Pairing.theory, Theories.DHGroup.theory]
abbrev Sig : GProtocolSignature := Model.sig theories FASig.none
@[reducible] def model : DYModel FASig.none := { theories, protocolRules := [] }
abbrev interp : Interpretation theories Sig := .embed theories FASig.none
abbrev imgs : List (SplitAttacker.TheoryImage Sig) := SplitAttacker.images interp

instance destructors : DestructorRules Sig.toGTermSignature where
  rules := pairing theories (by simp [theories])
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem wellKinded : SplitAttacker.wellKinded imgs = true := by decide +kernel

example : SplitAttacker.baseTheories theories = [Theories.DHGroup.theory] := rfl

def theorySymbols : Engine.Theories.DHGroup.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.DHGroup.theory) (interp.map (by simp [theories]))

def rtheory : RTheory Sig.toGTermSignature :=
  RTheory.withDestructors (Theories.DHGroup.rtheory theorySymbols) destructors
    (Theories.DHGroup.rtheory_composable theorySymbols) ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry Sig := SplitAttacker.registry imgs model.protocolRules

instance : ModuloTheory registry :=
  inferInstanceAs (ModuloTheory (SplitAttacker.registry imgs model.protocolRules))
instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations imgs wellKinded
      (base := (Theories.DHGroup.rtheory theorySymbols).equations)
      (Theories.NormalizedEquationalTheory.equationalEq_builtin_equations interp rfl)
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

end DH

/-! ## Additive Diffie–Hellman -/

namespace DHModule

def theories : List Theory := [Theories.Pairing.theory, Theories.DHModule.theory]
abbrev Sig : GProtocolSignature := Model.sig theories FASig.none
@[reducible] def model : DYModel FASig.none := { theories, protocolRules := [] }
abbrev interp : Interpretation theories Sig := .embed theories FASig.none
abbrev imgs : List (SplitAttacker.TheoryImage Sig) := SplitAttacker.images interp

instance destructors : DestructorRules Sig.toGTermSignature where
  rules := pairing theories (by simp [theories])
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem wellKinded : SplitAttacker.wellKinded imgs = true := by decide +kernel

example : SplitAttacker.baseTheories theories = [Theories.DHModule.theory] := rfl

def theorySymbols : Engine.Theories.DHModule.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.DHModule.theory) (interp.map (by simp [theories]))

def rtheory : RTheory Sig.toGTermSignature :=
  RTheory.withDestructors (Theories.NormalizedEquationalTheory.rtheory theorySymbols) destructors
    (Theories.NormalizedEquationalTheory.composable theorySymbols) ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry Sig := SplitAttacker.registry imgs model.protocolRules

instance : ModuloTheory registry :=
  inferInstanceAs (ModuloTheory (SplitAttacker.registry imgs model.protocolRules))
instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations imgs wellKinded
      (base := (Theories.NormalizedEquationalTheory.rtheory theorySymbols).equations)
      (Theories.NormalizedEquationalTheory.equationalEq_builtin_equations interp rfl)
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

end DHModule

/-! ## Multiset: its union is taken apart -/

namespace Multiset

def theories : List Theory := [Theories.Pairing.theory, Theories.Multiset.theory]
abbrev Sig : GProtocolSignature := Model.sig theories FASig.none
@[reducible] def model : DYModel FASig.none := { theories, protocolRules := [] }
abbrev interp : Interpretation theories Sig := .embed theories FASig.none
abbrev imgs : List (SplitAttacker.TheoryImage Sig) := SplitAttacker.images interp

instance destructors : DestructorRules Sig.toGTermSignature where
  rules := pairing theories (by simp [theories])
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem wellKinded : SplitAttacker.wellKinded imgs = true := by decide +kernel

example : SplitAttacker.baseTheories theories = [Tamalean.Spec.Theories.Multiset.theory] := rfl
example : (SplitAttacker.unionSymbols imgs).map (·.1.name) = ["mun"] := by decide +kernel

def theorySymbols : Engine.Theories.Multiset.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Tamalean.Spec.Theories.Multiset.theory)
    (interp.map (by simp [theories]))

def rtheory : RTheory Sig.toGTermSignature :=
  RTheory.withDestructors (RTheory.ofAC (AC.acSpec₁ theorySymbols.mun)) destructors
    (AC.ofAC_composable _) ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry Sig := SplitAttacker.registry imgs model.protocolRules

instance : ModuloTheory registry :=
  inferInstanceAs (ModuloTheory (SplitAttacker.registry imgs model.protocolRules))
instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations imgs wellKinded
      (Theories.NormalizedEquationalTheory.equationalEq_builtin_equations interp rfl)
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

end Multiset

/-! ## Diffie–Hellman and xor: two base theories -/

namespace DHXor

def theories : List Theory :=
  [Theories.Pairing.theory, Theories.DHGroup.theory, Theories.Xor.theory]
abbrev Sig : GProtocolSignature := Model.sig theories FASig.none
@[reducible] def model : DYModel FASig.none := { theories, protocolRules := [] }
abbrev interp : Interpretation theories Sig := .embed theories FASig.none
abbrev imgs : List (SplitAttacker.TheoryImage Sig) := SplitAttacker.images interp

instance destructors : DestructorRules Sig.toGTermSignature where
  rules := pairing theories (by simp [theories])
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem wellKinded : SplitAttacker.wellKinded imgs = true := by decide +kernel

abbrev dhSymbols : Engine.Theories.DHGroup.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.DHGroup.theory) (interp.map (by simp [theories]))
abbrev xorSymbols : Engine.Theories.Xor.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.Xor.theory) (interp.map (by simp [theories]))

/-- The model's base equations prove what the two implementations' prove together. -/
example (s t : Sig.GTerm) : EquationalEq (SplitAttacker.baseEquations imgs) s t ↔
    EquationalEq (EquationalTheory.equations dhSymbols ++ EquationalTheory.equations xorSymbols)
      s t := by
  simpa using SplitAttacker.equationalEq_baseEquations_of_forall₂ interp
    (Ts := [Theories.DHGroup.theory, Theories.Xor.theory]) rfl
    (.cons (fun _ => TheoryImpl.equations_symbolsIn _)
      (.cons (fun _ => TheoryImpl.equations_symbolsIn _) .nil)) s t

/-- The two theories as one. -/
def theorySymbols : Theories.TheoryList Sig.toGTermSignature :=
  ⟨[.of dhSymbols, .of xorSymbols], by decide⟩

def rtheory : RTheory Sig.toGTermSignature :=
  RTheory.withDestructors (Theories.NormalizedEquationalTheory.rtheory theorySymbols) destructors
    (Theories.NormalizedEquationalTheory.composable theorySymbols) ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry Sig := SplitAttacker.registry imgs model.protocolRules

instance : ModuloTheory registry :=
  inferInstanceAs (ModuloTheory (SplitAttacker.registry imgs model.protocolRules))
instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations imgs wellKinded
      (Theories.TheoryList.equationalEq_equations interp
        (Ts := [Theories.DHGroup.theory, Theories.Xor.theory]) rfl theorySymbols
        (.cons (fun _ => TheoryImpl.equations_symbolsIn _)
          (.cons (fun _ => TheoryImpl.equations_symbolsIn _) .nil)))
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

end DHXor

end Tamalean.Test.Theories.Links
