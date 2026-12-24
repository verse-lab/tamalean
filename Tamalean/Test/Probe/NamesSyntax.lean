module

public import Tamalean.Spec.Statements
public import Tamalean.Metatheory.SymbolRenaming.Attacker

/-!
# Probe: theories and models written over declared names

A theory declares its symbols (name and arity) and writes its equations and attacker rules over
its own declarations.  A model's symbols are the names its theories declare; its rules and
lemmas are written over them.  Its meaning is that of today's `Model` over that signature.
-/

@[expose] public section

namespace Tamalean.Test.Probe.NamesSyntax

open Tamalean.Spec
open GTermPattern (x y x_id y_id)

/-! ## Declarations and their signature -/

/-- Declared symbols: each name with its arity. -/
abbrev Decls : Type := List (String × Nat)

/-- The declared names. -/
def Decls.names (d : Decls) : List String := d.map Prod.fst

/-- A declared symbol is its declaration, as in Tamarin: a name with its arity. -/
abbrev Decls.Sym (d : Decls) : Type := {p : String × Nat // p ∈ d}

/-- A model's facts and actions, as today. -/
structure FASig where
  FactSym : Type
  factArity : FactSym → Nat
  persistent : FactSym → Bool
  factName : FactSym → String
  [deqFact : DecidableEq FactSym]
  ActionSym : Type
  actionArity : ActionSym → Nat
  actionName : ActionSym → String
  [deqAction : DecidableEq ActionSym]

/-- No facts and no actions: a theory's attacker rules use only `K`. -/
def FASig.none : FASig where
  FactSym := Empty
  factArity e := nomatch e
  persistent e := nomatch e
  factName e := nomatch e
  ActionSym := Empty
  actionArity e := nomatch e
  actionName e := nomatch e

/-- **The signature of declarations**, with facts and actions. -/
def Decls.sig (d : Decls) (FA : FASig) : GProtocolSignature where
  FunSym := d.Sym
  funArity p := p.val.2
  funName p := p.val.1
  deqFun := inferInstance
  funSymbols := d.attach
  funSymbols_complete p := List.mem_attach _ p
  ActionSym := FA.ActionSym
  actionArity := FA.actionArity
  actionName := FA.actionName
  deqAction := FA.deqAction
  FactSym := FA.FactSym
  factArity := FA.factArity
  persistent := FA.persistent
  factName := FA.factName
  deqFact := FA.deqFact

/-- A theory's own signature. -/
abbrev Decls.tsig (d : Decls) : GTermSignature := (d.sig FASig.none).toGTermSignature

/-- **A theory over names**: the symbols it declares, its equations and its attacker rules,
written over its own declarations. -/
structure NTheory where
  symbols : Decls
  equations : Equations symbols.tsig
  attackerRules : List (GLawfulProtocolRule (symbols.sig FASig.none)) := []

/-! ## Builtins -/

namespace SymEnc
def decls : Decls := [("senc", 2), ("sdec", 2)]
def senc : decls.Sym := ⟨("senc", 2), by decide⟩
def sdec : decls.Sym := ⟨("sdec", 2), by decide⟩
/-- `sdec(senc(x, y), y) = x`. -/
def theory : NTheory where
  symbols := decls
  equations := [(.func sdec [.func senc [x, y], y], x)]
end SymEnc

namespace Signing
def decls : Decls := [("sign", 2), ("verify", 3), ("pk", 1), ("true", 0)]
def sign : decls.Sym := ⟨("sign", 2), by decide⟩
def verify : decls.Sym := ⟨("verify", 3), by decide⟩
def pk : decls.Sym := ⟨("pk", 1), by decide⟩
def tru : decls.Sym := ⟨("true", 0), by decide⟩
/-- `verify(sign(x, y), x, pk(y)) = true`. -/
def theory : NTheory where
  symbols := decls
  equations := [(.func verify [.func sign [x, y], x, .func pk [y]], .func tru [])]
end Signing

namespace AsymEnc
def decls : Decls := [("aenc", 2), ("adec", 2), ("pk", 1)]
def aenc : decls.Sym := ⟨("aenc", 2), by decide⟩
def adec : decls.Sym := ⟨("adec", 2), by decide⟩
def pk : decls.Sym := ⟨("pk", 1), by decide⟩
/-- `adec(aenc(x, pk(y)), y) = x`. -/
def theory : NTheory where
  symbols := decls
  equations := [(.func adec [.func aenc [x, .func pk [y]], y], x)]
end AsymEnc

namespace Pairing
def decls : Decls := [("pair", 2), ("fst", 1), ("snd", 1)]
def pair : decls.Sym := ⟨("pair", 2), by decide⟩
def fst : decls.Sym := ⟨("fst", 1), by decide⟩
def snd : decls.Sym := ⟨("snd", 1), by decide⟩
def theory : NTheory where
  symbols := decls
  equations := [(.func fst [.func pair [x, y]], x), (.func snd [.func pair [x, y]], y)]
end Pairing

namespace Hashing
def decls : Decls := [("h", 1)]
def theory : NTheory where
  symbols := decls
  equations := []
end Hashing

namespace Multiset
def decls : Decls := [("mun", 2)]
def mun : decls.Sym := ⟨("mun", 2), by decide⟩
/-- `[K(x ++ y)] --> [K(x)]`. -/
def takeApart : GLawfulProtocolRule (decls.sig FASig.none) where
  rule :=
    { name := "take_apart_mun"
      params := [x_id, y_id]
      premises := [.K (.func mun [x, y])]
      actions := []
      conclusions := [.K x] }
  role := .attacker
  valid := by decide
def theory : NTheory where
  symbols := decls
  equations := Theories.AC.equations (TSig := decls.tsig) mun
  attackerRules := [takeApart]
end Multiset

/-- **The model's own symbols and equations** (`functions:`, `equations:`), as written. -/
def ConstructorSystem.theory (d : Decls) (eqs : Equations d.tsig) : NTheory :=
  { symbols := d, equations := eqs }

/-! ## Models -/

/-- All declarations of the theories. -/
def decls (ts : List NTheory) : Decls := ts.flatMap (·.symbols)

/-- A model's signature: the names its theories declare, with their facts and actions. -/
abbrev ModelSig (ts : List NTheory) (FA : FASig) : GProtocolSignature := (decls ts).sig FA

/-- Theories that declare one name agree on its arity. -/
def agree (d : Decls) : Bool := d.all fun p => d.all fun q => p.1 != q.1 || p.2 == q.2

/-- **A model's type check**: shared names agree on their arity, and every equation applies
each symbol to as many arguments as declared. -/
def LawfulModel (ts : List NTheory) : Bool :=
  agree (decls ts) && ts.all fun T => T.equations.all fun e => e.1.wellFormed && e.2.wellFormed

/-- **A model over names**. -/
structure NModel (FA : FASig) where
  theories : List NTheory
  protocolRules : List (GLawfulProtocolRule (ModelSig theories FA))
  restrictions : List (TraceFormula (ModelSig theories FA)) := []
  protocol : protocolRules.all (fun lr => decide (lr.role = .protocol)) = true := by decide
  lawful : LawfulModel theories = true := by decide

/-- A theory's symbol as the model's: the same declaration. -/
def embed {ts : List NTheory} {T : NTheory} (hT : T ∈ ts) (p : T.symbols.Sym) : (decls ts).Sym :=
  ⟨p.val, List.mem_flatMap.2 ⟨T, hT, p.2⟩⟩

/-- The model's equations: its theories', over the model's names. -/
def modelEquations (ts : List NTheory) (FA : FASig) :
    Equations (ModelSig ts FA).toGTermSignature :=
  ts.attach.flatMap fun ⟨T, hT⟩ => T.equations.map fun e =>
    (Metatheory.SymbolRenaming.term (embed hT) e.1,
      Metatheory.SymbolRenaming.term (embed hT) e.2)

/-- A theory's signature into the model's: its symbols by name, no facts or actions. -/
def embedMap {ts : List NTheory} {T : NTheory} (FA : FASig) (hT : T ∈ ts) :
    Metatheory.SymbolRenaming.SigMap (T.symbols.sig FASig.none) (ModelSig ts FA) where
  fn := embed hT
  fact e := nomatch e
  act e := nomatch e
  fn_arity _ := rfl
  fn_name _ := rfl
  fact_arity e := nomatch e
  fact_persistent e := nomatch e
  act_arity e := nomatch e

/-- The theories' attacker rules, over the model's names. -/
def theoryRules (ts : List NTheory) (FA : FASig) : List (GLawfulProtocolRule (ModelSig ts FA)) :=
  ts.attach.flatMap fun ⟨T, hT⟩ =>
    T.attackerRules.map (Metatheory.SymbolRenaming.lawfulRule (embedMap FA hT))

/-- **What a model over names means**: today's model over its declared names. -/
def NModel.toModel {FA : FASig} (M : NModel FA) : Model (ModelSig M.theories FA) where
  builtins := []
  symbols_nodup := List.nodup_nil
  shared_unowned := by simp
  userEquations := modelEquations M.theories FA
  attacker := [TextbookAttacker.fr _, TextbookAttacker.recv _, TextbookAttacker.send _,
    TextbookAttacker.pub _, TextbookAttacker.fresh _] ++
    (ModelSig M.theories FA).funSymbols.map (TextbookAttacker.apply _) ++ theoryRules M.theories FA
  protocolRules := M.protocolRules
  restrictions := M.restrictions
  protocol := M.protocol

/-- An all-traces lemma of a model over names. -/
def NModel.Holds {FA : FASig} (M : NModel FA) (φ : TraceFormula (ModelSig M.theories FA)) :
    Prop :=
  M.toModel.Holds φ

/-- An exists-trace lemma of a model over names. -/
def NModel.Sat {FA : FASig} (M : NModel FA) (ψ : TraceFormula (ModelSig M.theories FA)) :
    Prop :=
  M.toModel.Sat ψ

end Tamalean.Test.Probe.NamesSyntax
