module

public import Tamalean.Test.Probe.TheoryImplModels
meta import Tamalean.Test.Probe.TheoryImplModels
meta import Tamalean.Metatheory

/-!
# Probe: a builtin that finds its symbols by name

A variant of the builtins' values with no symbol arguments: the value looks its symbols up by
Tamarin's names in the model's signature (`GTermSignature.funName`).  A signature without them
gets the empty theory.  These values would live in the specification; they are here because the
probe does not change it.
-/

@[expose] public section

namespace Tamalean.Test.Probe.ByName

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory Tamalean.Test.Frontend.Builtins

/-- The symbol named `n`, if the signature has one. -/
def symbolNamed (TSig : GTermSignature) (n : String) : Option TSig.FunSym :=
  TSig.funSymbols.find? (TSig.funName · == n)

/-- **xor, by name**: the symbols `xor` and `zero` of the model. -/
def Xor.theory (Sig : GProtocolSignature) : Theory Sig :=
  match symbolNamed Sig.toGTermSignature "xor", symbolNamed Sig.toGTermSignature "zero" with
  | some x, some z => Spec.Theories.Xor.theory x z
  | _, _ => ⟨[], [], []⟩

/-- **Signing, by name**: `sign`, `verify`, `pk` and `true`. -/
def Signing.theory (Sig : GProtocolSignature) : Theory Sig :=
  match symbolNamed Sig.toGTermSignature "sign", symbolNamed Sig.toGTermSignature "verify",
    symbolNamed Sig.toGTermSignature "pk", symbolNamed Sig.toGTermSignature "true" with
  | some s, some v, some p, some t => Spec.Theories.Signing.theory s v p t
  | _, _, _, _ => ⟨[], [], []⟩

/-- **Asymmetric encryption, by name**: `aenc`, `adec` and `pk`, the same `pk` as signing's. -/
def AsymmetricEncryption.theory (Sig : GProtocolSignature) : Theory Sig :=
  match symbolNamed Sig.toGTermSignature "aenc", symbolNamed Sig.toGTermSignature "adec",
    symbolNamed Sig.toGTermSignature "pk" with
  | some e, some d, some p => Spec.Theories.AsymmetricEncryption.theory e d p
  | _, _, _ => ⟨[], [], []⟩

/-- **xor's implementation, by name**: the engine's, at the symbols the value finds. -/
instance Xor.impl (Sig : GProtocolSignature) : TheoryImpl (Xor.theory Sig) where
  rtheory _ :=
    match symbolNamed Sig.toGTermSignature "xor", symbolNamed Sig.toGTermSignature "zero" with
    | some x, some z => Theories.Xor.rtheory x z
    | _, _ => RTheory.ofAC (AC.ACSpec.empty _)
  equationalEq_iff _ s t := by
    unfold Xor.theory
    split <;> exact .rfl
  composable _ := by
    split
    · exact Theories.Xor.rtheory_composable _ _
    · exact AC.ofAC_composable _
  layerAtomsClosed _ := by
    split
    · exact Theories.Xor.rtheory_layerAtomsClosed _ _
    · exact AC.ofAC_layerAtomsClosed _

/-- Found at the model's signature. -/
example : TheoryImpl (Xor.theory FbXor.protocolSig) := inferInstance

/-- At the model's signature, the value by name is the value at the model's symbols. -/
example : Xor.theory FbXor.protocolSig = Spec.Theories.Xor.theory (Sig := FbXor.protocolSig) .xor .zero :=
  rfl

section
open FbXor

/-- The model's rewrite theory with the base found by name. -/
def rtheoryByName : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors (TheoryImpl.rtheory (T := Xor.theory protocolSig) rfl) destructors
    (TheoryImpl.composable _) ⟨by decide, by decide, by decide⟩

example : rtheoryByName = rtheory := rfl

end

/-! ## A symbol two builtins share, by name -/

tamarin_theory PkShared
builtins: signing, asymmetric-encryption
rule A: [Fr(~k)] --> [Out(pk(~k))]
end

/-- Signing and asymmetric encryption find the one `pk` of the model. -/
example : (Signing.theory PkShared.protocolSig).symbols[2]? = some .pk ∧
    (AsymmetricEncryption.theory PkShared.protocolSig).symbols[2]? = some .pk := by decide

end Tamalean.Test.Probe.ByName
