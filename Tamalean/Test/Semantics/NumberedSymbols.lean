module

public import Tamalean.Metatheory.SymbolRenaming.Numbered
public meta import Lean.Elab.Tactic

/-!
# A model and its numbered twin have the same lemmas

A model over pairing, symmetric encryption, signing and asymmetric encryption (whose `pk` is one
symbol), and its rules, equations and lemma over the positions of its symbols (`numberedSig`),
written out with numbers for symbols.  The twin renamed back (`ofNumbered`) is the model's, by
`rfl`, and the model's signature lists each symbol once (`nodup_funSymbols_sig`, for every model);
so the model's lemma holds iff the numbered lemma holds of the twin.
-/

@[expose] public section

namespace Tamalean.Test.Semantics.NumberedSymbols

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory.SymbolRenaming
open GTermPattern (x y)

inductive Fct | Key deriving DecidableEq
inductive Act | Secret deriving DecidableEq

def FA : FASig where
  FactSym := Fct
  factArity _ := 1
  persistent _ := true
  factName _ := "Key"
  ActionSym := Act
  actionArity _ := 1
  actionName _ := "Secret"

def theories : List Theory :=
  [Theories.Pairing.theory, Theories.SymmetricEncryption.theory, Theories.Signing.theory,
    Theories.AsymmetricEncryption.theory]

abbrev Sig : GProtocolSignature := Model.sig theories FA

def pair : Sig.FunSym := ⟨Theories.Pairing.pair, by decide⟩
def senc : Sig.FunSym := ⟨Theories.SymmetricEncryption.senc, by decide⟩
def pk : Sig.FunSym := ⟨Theories.Signing.pk, by decide⟩
def aenc : Sig.FunSym := ⟨Theories.AsymmetricEncryption.aenc, by decide⟩

def key : GLawfulProtocolRule Sig where
  rule := { name := "key", params := [⟨0⟩], premises := [.Fr x], actions := [],
            conclusions := [.ProtoFact Fct.Key [x], .Out (.func pk [x])] }

def send : GLawfulProtocolRule Sig where
  rule := { name := "send", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact Fct.Key [x], .Fr y],
            actions := [.ProtoAction Act.Secret [y]],
            conclusions := [.Out (.func aenc [.func senc [.func pair [y, y], x], .func pk [x]])] }

@[reducible] def model : DYModel FA where
  theories := theories
  protocolRules := [key, send]

/-- `∀ n #i. Secret(n)@i ⇒ ¬ ∃ #j. K(n)@j`. -/
def secrecy : TraceFormula Sig :=
  .allM .fresh ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction Act.Secret [x]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K x) ⟨1⟩)))))

/-! ## The numbered twin -/

open Lean Elab Tactic Meta in
/-- Close `a = b` by `rfl`, checked by the kernel alone (the elaborator does not evaluate a
model's list of symbols). -/
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let some (_, a, b) := (← whnfR (← g.getType)).eq? | throwError "kernel_rfl: not an equation"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
  return []

abbrev NSig : GProtocolSignature := numberedSig Sig

theorem length_funSymbols : Sig.funSymbols.length = 11 := by decide +kernel

/-- The symbol at position `i`: pair 0, fst 1, snd 2, senc 3, sdec 4, sign 5, verify 6, pk 7,
true 8, aenc 9, adec 10. -/
def at_ (i : Fin 11) : NSig.FunSym := Fin.cast length_funSymbols.symm i

local notation "u" i => (GTerm.metaVar (TermMetaId.mk i) : NSig.GTermPattern)

def nEquations : Equations NSig.toGTermSignature :=
  [(.func (at_ 1) [.func (at_ 0) [u 0, u 1]], u 0), (.func (at_ 2) [.func (at_ 0) [u 0, u 1]], u 1),
    (.func (at_ 4) [.func (at_ 3) [u 0, u 1], u 1], u 0),
    (.func (at_ 6) [.func (at_ 5) [u 0, u 1], u 0, .func (at_ 7) [u 1]], .func (at_ 8) []),
    (.func (at_ 10) [.func (at_ 9) [u 0, .func (at_ 7) [u 1]], u 1], u 0)]

def nRules : List (GLawfulProtocolRule NSig) :=
  [{ rule := { name := "key", params := [⟨0⟩], premises := [.Fr (u 0)], actions := [],
               conclusions := [.ProtoFact Fct.Key [u 0], .Out (.func (at_ 7) [u 0])] } },
   { rule := { name := "send", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact Fct.Key [u 0], .Fr (u 1)],
               actions := [.ProtoAction Act.Secret [u 1]],
               conclusions := [.Out (.func (at_ 9) [.func (at_ 3) [.func (at_ 0) [u 1, u 1], u 0],
                 .func (at_ 7) [u 0]])] } }]

def nSecrecy : TraceFormula NSig :=
  .allM .fresh ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction Act.Secret [u 0]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K (u 0)) ⟨1⟩)))))

/-- A symbol's position is its first place among the model's declarations. -/
example : (toNumbered.fn pk).val = 7 := by decide +kernel

/-- The twin renamed back is the model: its rules, equations and lemma. -/
theorem rules_eq : model.rules =
    withRules Sig (([] : List (GLawfulProtocolRule NSig)).map (·.rename ofNumbered)) ++
      nRules.map (·.rename ofNumbered) := rfl
theorem equations_eq : model.equations = nEquations.rename ofNumbered.fn := by kernel_rfl
theorem secrecy_eq : secrecy = formula ofNumbered nSecrecy := rfl

/-- **The model's lemma holds iff the numbered lemma holds of the twin.** -/
theorem holds_iff : model.Holds secrecy ↔ Holds (withRules NSig [] ++ nRules) nEquations [] nSecrecy := by
  rw [holds_model, rules_eq, equations_eq, secrecy_eq]
  exact (iso_of ofNumbered (toNumbered_ofNumbered (nodup_funSymbols_sig _ _)) ofNumbered_toNumbered
    [] nRules nEquations []).holds_iff nSecrecy

end Tamalean.Test.Semantics.NumberedSymbols
