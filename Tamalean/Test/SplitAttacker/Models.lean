module

public import Tamalean.Metatheory.SplitAttacker.Statements
public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Metatheory.Theories.Xor.Table

/-!
# A model written by hand

A model over pairing, xor and symmetric encryption, written as a `DYModel` without the frontend:

* xor is its one base theory, pairing and symmetric encryption are layers, and the theories bring
  no attacker rule;
* its split registry: the theory deconstructions at xor's symbols and a destruction rule per
  destructor equation, in the order of the theory list;
* its carrier: xor's table (`Theories.Xor.normalized`) at xor's symbols in the model
  (`TheoryImpl.symbolsIn`), under the layer of destructor equations, whose certificate serves the
  model's equations (`NormalizedEquationalTheory.equationalEq_builtin_equations`);
* its all-traces statement of a closed formula is the statement over the textbook registry.

Last, the protocol against an attacker without `pub` is a `Model`, not a `DYModel`: a model with
its own meaning, which the engine proves no lemma of.
-/

@[expose] public section

namespace Tamalean.Test.SplitAttacker.Models

open Tamalean.Metatheory Tamalean.Engine Tamalean.Spec
open GTermPattern (x y)

inductive Fact | St deriving DecidableEq
inductive Action | Secret deriving DecidableEq

def FA : FASig where
  FactSym := Fact
  factArity _ := 1
  persistent _ := false
  factName _ := "St"
  ActionSym := Action
  actionArity _ := 1
  actionName _ := "Secret"

def theories : List Theory :=
  [Theories.Pairing.theory, Theories.Xor.theory, Theories.SymmetricEncryption.theory]

abbrev protocolSig : GProtocolSignature := Model.sig theories FA

namespace Fun
def pair : protocolSig.FunSym := ⟨Theories.Pairing.pair, by decide⟩
def fst : protocolSig.FunSym := ⟨Theories.Pairing.fst, by decide⟩
def snd : protocolSig.FunSym := ⟨Theories.Pairing.snd, by decide⟩
def xor : protocolSig.FunSym := ⟨Theories.Xor.xor, by decide⟩
def senc : protocolSig.FunSym := ⟨Theories.SymmetricEncryption.senc, by decide⟩
def sdec : protocolSig.FunSym := ⟨Theories.SymmetricEncryption.sdec, by decide⟩
end Fun

def send : GLawfulProtocolRule protocolSig where
  rule :=
    { name := "send", params := [⟨0⟩, ⟨1⟩], premises := [.Fr x, .Fr y],
      actions := [.ProtoAction .Secret [x]],
      conclusions := [.Out (.func Fun.senc [.func Fun.xor [x, y], y])] }

/-- Reducible, as the frontend's: instances keyed on `protocolSig` then serve statements over
`Model.sig model.theories FA`. -/
@[reducible] def model : DYModel FA := { theories, protocolRules := [send] }

/-- The model's interpretation of its theories. -/
abbrev interp : Interpretation theories protocolSig := .embed theories FA

/-- The theories' images under it. -/
abbrev imgs : List (SplitAttacker.TheoryImage protocolSig) := SplitAttacker.images interp

/-! ## The destructors and the split registry -/

def fstAxiom : GRewriteRule protocolSig.toGTermSignature :=
  { head := Fun.fst, args := [.func Fun.pair [x, y]], rhs := x }
def sndAxiom : GRewriteRule protocolSig.toGTermSignature :=
  { head := Fun.snd, args := [.func Fun.pair [x, y]], rhs := y }
def sdecAxiom : GRewriteRule protocolSig.toGTermSignature :=
  { head := Fun.sdec, args := [.func Fun.senc [x, y], y], rhs := x }

instance destructors : DestructorRules protocolSig.toGTermSignature where
  rules := [fstAxiom, sndAxiom, sdecAxiom]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem model_wellKinded : SplitAttacker.wellKinded imgs = true := by decide +kernel

example : SplitAttacker.baseTheories theories = [Theories.Xor.theory] := rfl
example : SplitAttacker.unionSymbols imgs = [] := rfl
example : (SplitAttacker.theorySymbols imgs).map (·.1.name) = ["xor", "zero"] := by decide
example :
    (SplitAttacker.destructorRules imgs).map (·.rule.head.1.name) = ["fst", "snd", "sdec"] := by
  decide +kernel
example : (SplitAttacker.registry imgs model.protocolRules).rules.map (·.rule.name) =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "ku_pair", "ku_xor", "ku_zero",
      "ku_senc", "kd_fst", "kd_snd", "kd_sdec", "d_xor_0", "d_xor_1", "send"] := by decide +kernel

/-! ## The carrier: xor's table under the destructor equations -/

def theorySymbols : Tamalean.Engine.Theories.Xor.Symbols protocolSig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.Xor.theory) (interp.map (by simp [theories]))

def rtheory : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors (Theories.NormalizedEquationalTheory.rtheory theorySymbols) destructors
    (Theories.NormalizedEquationalTheory.composable theorySymbols)
    ⟨by decide, by decide, by decide⟩

abbrev registry : GRuleRegistry protocolSig := SplitAttacker.registry imgs model.protocolRules

instance : ModuloTheory registry :=
  inferInstanceAs (ModuloTheory (SplitAttacker.registry imgs model.protocolRules))
instance : RegistryCarrier registry := ⟨GTheory.ofRTheory rtheory⟩
instance : LawfulCarrier registry :=
  LawfulCarrier.ofCarrier registry _ rfl
    (SplitAttacker.isNormalizingFor_equations imgs model_wellKinded
      (Theories.NormalizedEquationalTheory.equationalEq_builtin_equations interp rfl)
      (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm))
    (fun _ => rfl) (fun _ => rfl)

example {φ : TraceFormula protocolSig} (hφ : (φ.toNNF true).closed = true) :
    model.Holds φ ↔ ModuloTheory.Holds registry.textbook φ :=
  SplitAttacker.holds_iff_of_nil model rfl hφ

example : Prop := SplitAttacker.Holds imgs model.protocolRules .tt

/-! ## A model with another attacker -/

/-- The protocol against an attacker without `pub`. -/
def noPub : Model FA :=
  { model.toModel with attacker := model.attacker.filter (·.rule.name != "pub") }

example : noPub.attacker.length + 1 = model.attacker.length := by decide +kernel

end Tamalean.Test.SplitAttacker.Models
