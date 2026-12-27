module

public import Tamalean.Metatheory.SymbolRenaming.Numbered

/-!
# A model over declared names and its numbered twin have the same lemmas

A signature whose function symbols are declarations (a name and an arity, with a proof that the
signature declares them), a model over it, and the model's twin over the positions of the
declarations (`numberedSig`), written out with numbers for symbols.  The twin renamed back
(`ofNumbered`) is the model, by `rfl`, and the declarations have no duplicates, by `decide`; so
a lemma holds of the model iff its numbered statement holds of the twin.
-/

@[expose] public section

namespace Tamalean.Test.Semantics.NumberedSymbols

open Tamalean.Spec Tamalean.Metatheory.SymbolRenaming

inductive Fact | Key | St deriving DecidableEq
inductive Act | Secret deriving DecidableEq

def decls : List (String × Nat) := [("pair", 2), ("fst", 1), ("snd", 1), ("senc", 2), ("sdec", 2)]

/-- The signature over the declarations. -/
def Sig : GProtocolSignature where
  FunSym := {d : String × Nat // d ∈ decls}
  funArity d := d.val.2
  funName d := d.val.1
  funSymbols := decls.attach
  funSymbols_complete := List.mem_attach _
  ActionSym := Act
  actionArity _ := 1
  actionName _ := "Secret"
  FactSym := Fact
  factArity | .Key => 1 | .St => 2
  persistent | .Key => true | .St => false
  factName | .Key => "Key" | .St => "St"

theorem decls_nodup : Sig.funSymbols.Nodup := by decide

/-! ## The model over the declarations -/

def pair : Sig.FunSym := ⟨("pair", 2), by decide⟩
def fst : Sig.FunSym := ⟨("fst", 1), by decide⟩
def snd : Sig.FunSym := ⟨("snd", 1), by decide⟩
def senc : Sig.FunSym := ⟨("senc", 2), by decide⟩
def sdec : Sig.FunSym := ⟨("sdec", 2), by decide⟩

local notation "v" i => (GTerm.metaVar (TermMetaId.mk i) : Sig.GTermPattern)

def model : Model Sig where
  userEquations :=
    [(.func fst [.func pair [v 0, v 1]], v 0), (.func snd [.func pair [v 0, v 1]], v 1),
      (.func sdec [.func senc [v 0, v 1], v 1], v 0)]
  attacker := withRules Sig []
  protocolRules :=
    [{ rule := { name := "key", params := [⟨0⟩], premises := [.Fr (v 0)], actions := [],
                 conclusions := [.ProtoFact .Key [v 0]] } },
     { rule := { name := "send", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact .Key [v 0], .Fr (v 1)],
                 actions := [.ProtoAction .Secret [v 1]],
                 conclusions := [.Out (.func senc [.func pair [v 1, v 1], v 0]),
                   .ProtoFact .St [v 1, v 0]] } }]

/-- `∀ n #i. Secret(n)@i ⇒ ¬ ∃ #j. K(n)@j`. -/
def secrecy : TraceFormula Sig :=
  .allM .fresh ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Secret [v 0]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K (v 0)) ⟨1⟩)))))

/-! ## Its numbered twin -/

abbrev NSig : GProtocolSignature := numberedSig Sig

local notation "w" i => (GTerm.metaVar (TermMetaId.mk i) : NSig.GTermPattern)

/-- The symbol at position `i`. -/
local notation "#" i => (⟨i, by decide⟩ : NSig.FunSym)

def nModel : Model NSig where
  userEquations :=
    [(.func (#1) [.func (#0) [w 0, w 1]], w 0), (.func (#2) [.func (#0) [w 0, w 1]], w 1),
      (.func (#4) [.func (#3) [w 0, w 1], w 1], w 0)]
  attacker := withRules NSig []
  protocolRules :=
    [{ rule := { name := "key", params := [⟨0⟩], premises := [.Fr (w 0)], actions := [],
                 conclusions := [.ProtoFact .Key [w 0]] } },
     { rule := { name := "send", params := [⟨0⟩, ⟨1⟩], premises := [.ProtoFact .Key [w 0], .Fr (w 1)],
                 actions := [.ProtoAction .Secret [w 1]],
                 conclusions := [.Out (.func (#3) [.func (#0) [w 1, w 1], w 0]),
                   .ProtoFact .St [w 1, w 0]] } }]

def nSecrecy : TraceFormula NSig :=
  .allM .fresh ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Secret [w 0]) ⟨0⟩)
    (.neg (.exT ⟨1⟩ (.action (.K (w 0)) ⟨1⟩)))))

/-- A symbol's position is its place in the declarations. -/
example : (toNumbered.fn senc).val = 3 := by decide

/-- The twin, renamed back, is the model. -/
theorem iso : ModelIso ofNumbered toNumbered nModel model :=
  modelIso_of ofNumbered (toNumbered_ofNumbered decls_nodup) ofNumbered_toNumbered (extra := [])
    rfl rfl rfl rfl rfl

/-- The lemma holds of the model iff its numbered statement holds of the twin. -/
example : model.Holds secrecy ↔ nModel.Holds nSecrecy := iso.holds_iff nSecrecy

example : model.Sat secrecy ↔ nModel.Sat nSecrecy := iso.sat_iff nSecrecy

end Tamalean.Test.Semantics.NumberedSymbols
