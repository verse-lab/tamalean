module

public import Tamalean.Spec.Model

/-!
# Hashing, the encryptions, the signings and pairing as builtins

A model with `builtins: asymmetric-encryption, signing` and pairing, built by hand: one `pk`,
shared by both builtins, as in Tamarin.  Its three conditions on builtins hold by `decide`, and
its equations are the four Tamarin gives.  A model with both signings and asymmetric encryption
is accepted too.  A model where signing's `pk` is played by hashing's `h` fails
`shared_unowned`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.SubtermBuiltins

open GTermPattern (x y)

/-- The function symbols: those of asymmetric encryption, signing, revealing signing, hashing
and pairing, with one `pk` and one `true`. -/
inductive Fun where
  | aenc | adec | pk | sign | verify | «true» | revealSign | revealVerify | getMessage | h
  | pair | fst | snd
  deriving DecidableEq

/-- The term signature. -/
def tsig : GTermSignature where
  FunSym := Fun
  funArity
    | .aenc | .adec | .sign | .revealSign | .pair => 2
    | .verify | .revealVerify => 3
    | .pk | .getMessage | .h | .fst | .snd => 1
    | .true => 0
  funName
    | .aenc => "aenc" | .adec => "adec" | .pk => "pk" | .sign => "sign" | .verify => "verify"
    | .true => "true" | .revealSign => "revealSign" | .revealVerify => "revealVerify"
    | .getMessage => "getMessage" | .h => "h" | .pair => "pair" | .fst => "fst" | .snd => "snd"
  funSymbols := [.aenc, .adec, .pk, .sign, .verify, .true, .revealSign, .revealVerify,
    .getMessage, .h, .pair, .fst, .snd]
  isDestructor
    | .adec | .verify | .revealVerify | .getMessage | .fst | .snd => true
    | _ => false

/-- The protocol signature: no facts and no actions of its own. -/
def sig : GProtocolSignature where
  toGTermSignature := tsig
  FactSym := Empty
  ActionSym := Empty
  factArity := fun s => nomatch s
  actionArity := fun a => nomatch a
  persistent := fun s => nomatch s
  factName := fun s => nomatch s
  actionName := fun a => nomatch a
  deqFact := fun a _ => nomatch a
  deqAction := fun a _ => nomatch a

def asymSymbols : Theories.AsymmetricEncryption.Symbols sig.toGTermSignature :=
  ⟨.aenc, .adec, .pk, rfl⟩
def signingSymbols : Theories.Signing.Symbols sig.toGTermSignature :=
  ⟨.sign, .verify, .pk, .true, rfl⟩
def revealingSymbols : Theories.RevealingSigning.Symbols sig.toGTermSignature :=
  ⟨.revealSign, .revealVerify, .getMessage, .pk, .true, rfl⟩
def hashingSymbols : Theories.Hashing.Symbols sig.toGTermSignature :=
  ⟨.h, rfl⟩
def pairingSymbols : Theories.Pairing.Symbols sig.toGTermSignature :=
  ⟨.pair, .fst, .snd, rfl⟩

/-- **`builtins: asymmetric-encryption, signing`, with pairing.**  `pk` plays a role in both
builtins; the three conditions on builtins hold by `decide` (their defaults). -/
def model : DYModel sig where
  builtins := [⟨asymSymbols⟩, ⟨signingSymbols⟩, ⟨pairingSymbols⟩]
  userEquations := []
  protocolRules := []

/-- The model's equations are Tamarin's four: `adec(aenc(x, pk(y)), y) = x`,
`verify(sign(x, y), x, pk(y)) = true`, `fst(<x, y>) = x` and `snd(<x, y>) = y`. -/
example : model.equations =
    [ (.func Fun.adec [.func Fun.aenc [x, .func Fun.pk [y]], y], x),
      (.func Fun.verify [.func Fun.sign [x, y], x, .func Fun.pk [y]], .func Fun.true []),
      (.func Fun.fst [.func Fun.pair [x, y]], x),
      (.func Fun.snd [.func Fun.pair [x, y]], y) ] := rfl

/-- **Both signings and asymmetric encryption, with hashing and pairing**: one `pk` and one
`true`, shared by three builtins.  Accepted, as in Tamarin. -/
def allModel : DYModel sig where
  builtins := [⟨hashingSymbols⟩, ⟨asymSymbols⟩, ⟨signingSymbols⟩, ⟨revealingSymbols⟩,
    ⟨pairingSymbols⟩]
  userEquations := []
  protocolRules := []

/-- Signing's `pk` played by hashing's `h`. -/
def signingWithH : Theories.Signing.Symbols sig.toGTermSignature :=
  ⟨.sign, .verify, .h, .true, rfl⟩

/-- The builtins of a model with hashing, and signing whose `pk` is `h`. -/
def hBuiltins : List (Model.Builtin sig.toGTermSignature) :=
  [⟨hashingSymbols⟩, ⟨signingWithH⟩]

/-- The other two conditions hold for these builtins. -/
example : (hBuiltins.map (·.theory.kind)).Nodup ∧
    (hBuiltins.flatMap fun b => b.theory.symbols b.S).Nodup := by decide

/-- **`shared_unowned` rejects them**: `h` is hashing's own symbol, and signing shares it. -/
example : ¬ ∀ f ∈ hBuiltins.flatMap (fun b => b.theory.sharedSymbols b.S),
    f ∉ hBuiltins.flatMap (fun b => b.theory.symbols b.S) := by
  decide

end Tamalean.Test.Theories.SubtermBuiltins
