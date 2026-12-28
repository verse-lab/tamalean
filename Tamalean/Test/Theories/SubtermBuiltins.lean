module

public import Tamalean.Spec.Model

/-!
# Hashing, the encryptions, the signings and pairing as theories

A model with `builtins: asymmetric-encryption, signing` and pairing, built by hand: one `pk`,
declared by both builtins, as in Tamarin.  Its equations are the four Tamarin gives.  A model with
both signings, asymmetric encryption and hashing is accepted too.  A model that declares `pk` with
another arity next to signing's is rejected (`signature_wf`), as in Tamarin.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.SubtermBuiltins

open GTermPattern (x y)

/-- `builtins: asymmetric-encryption, signing`, with pairing. -/
def theories : List Theory :=
  [Theories.AsymmetricEncryption.theory, Theories.Signing.theory, Theories.Pairing.theory]

abbrev Sig : GProtocolSignature := Model.sig theories FASig.none

def aenc : Sig.FunSym := ⟨Theories.AsymmetricEncryption.aenc, by decide⟩
def adec : Sig.FunSym := ⟨Theories.AsymmetricEncryption.adec, by decide⟩
def pk : Sig.FunSym := ⟨Theories.Signing.pk, by decide⟩
def sign : Sig.FunSym := ⟨Theories.Signing.sign, by decide⟩
def verify : Sig.FunSym := ⟨Theories.Signing.verify, by decide⟩
def «true» : Sig.FunSym := ⟨Theories.Signing.true, by decide⟩
def pair : Sig.FunSym := ⟨Theories.Pairing.pair, by decide⟩
def fst : Sig.FunSym := ⟨Theories.Pairing.fst, by decide⟩
def snd : Sig.FunSym := ⟨Theories.Pairing.snd, by decide⟩

/-- **The model**: its well-formedness holds by `decide` (the defaults). -/
def model : DYModel FASig.none where
  theories := theories
  protocolRules := []

/-- One `pk`: the model's symbols are its declarations, each once. -/
example : Sig.funSymbols.map (·.1.name) =
    ["aenc", "adec", "pk", "sign", "verify", "true", "pair", "fst", "snd"] := by decide

/-- The model's equations are Tamarin's four: `adec(aenc(x, pk(y)), y) = x`,
`verify(sign(x, y), x, pk(y)) = true`, `fst(<x, y>) = x` and `snd(<x, y>) = y`. -/
example : model.equations =
    [ (.func adec [.func aenc [x, .func pk [y]], y], x),
      (.func verify [.func sign [x, y], x, .func pk [y]], .func «true» []),
      (.func fst [.func pair [x, y]], x),
      (.func snd [.func pair [x, y]], y) ] := rfl

/-- **Both signings and asymmetric encryption, with hashing and pairing**: one `pk` and one
`true`, declared by three builtins.  Accepted, as in Tamarin. -/
def allModel : DYModel FASig.none where
  theories := [Theories.Hashing.theory, Theories.AsymmetricEncryption.theory,
    Theories.Signing.theory, Theories.RevealingSigning.theory, Theories.Pairing.theory]
  protocolRules := []

/-- **A `pk` of arity two next to signing's is rejected**, as Tamarin rejects it. -/
example : Decl.oneArityPerName (Model.decls
    [Theories.Signing.theory, Theories.ConstructorSystem.theory [⟨"pk", 2⟩] []]) = false := by
  decide

end Tamalean.Test.Theories.SubtermBuiltins
