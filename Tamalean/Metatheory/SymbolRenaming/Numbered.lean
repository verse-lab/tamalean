module

public import Tamalean.Metatheory.SymbolRenaming.Attacker

/-!
# A signature's twin over its symbols' positions

Every signature has a twin whose function symbols are the positions in its list of function
symbols (`numberedSig`, over `Fin Sig.funSymbols.length`), with the same names, arities, facts and
actions.  The two are related by renaming both ways: a symbol goes to its first position
(`toNumbered`), a position to the symbol there (`ofNumbered`).  `ofNumbered` undoes `toNumbered`
always (`ofNumbered_toNumbered`), and the converse holds when the list has no duplicates
(`toNumbered_ofNumbered`), so a model and its numbered twin have the same lemmas (`ModelIso`).
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec

variable (Sig : GProtocolSignature)

/-- A position in the signature's list of function symbols. -/
abbrev NumSym : Type := Fin Sig.funSymbols.length

/-- **The signature over the positions**: the symbol at a position gives its arity and name; the
facts and actions are the signature's. -/
def numberedSig : GProtocolSignature where
  FunSym := NumSym Sig
  funArity i := Sig.funArity Sig.funSymbols[i]
  funName i := Sig.funName Sig.funSymbols[i]
  deqFun := inferInstance
  funSymbols := List.finRange _
  funSymbols_complete := List.mem_finRange
  ActionSym := Sig.ActionSym
  actionArity := Sig.actionArity
  actionName := Sig.actionName
  deqAction := Sig.deqAction
  FactSym := Sig.FactSym
  factArity := Sig.factArity
  persistent := Sig.persistent
  factName := Sig.factName
  deqFact := Sig.deqFact

/-- The first position of a function symbol. -/
def position (f : Sig.FunSym) : NumSym Sig :=
  ⟨Sig.funSymbols.idxOf f, List.idxOf_lt_length_of_mem (Sig.funSymbols_complete f)⟩

theorem getElem_position (f : Sig.FunSym) : Sig.funSymbols[position Sig f] = f :=
  List.getElem_idxOf _

variable {Sig}

/-- **From the symbols to their positions.** -/
def toNumbered : SigMap Sig (numberedSig Sig) where
  fn := position Sig
  fact s := s
  act a := a
  fn_arity f := congrArg Sig.funArity (getElem_position Sig f)
  fn_name f := congrArg Sig.funName (getElem_position Sig f)
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

/-- **From the positions to the symbols there.** -/
def ofNumbered : SigMap (numberedSig Sig) Sig where
  fn (i : NumSym Sig) := Sig.funSymbols[i]
  fact s := s
  act a := a
  fn_arity _ := rfl
  fn_name _ := rfl
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

theorem ofNumbered_toNumbered : (ofNumbered (Sig := Sig)).LeftInv toNumbered where
  fn f := getElem_position Sig f
  fact _ := rfl
  act _ := rfl

theorem toNumbered_ofNumbered (h : Sig.funSymbols.Nodup) :
    (toNumbered (Sig := Sig)).LeftInv ofNumbered where
  fn (i : NumSym Sig) := Fin.ext (List.Nodup.idxOf_getElem h i i.2)
  fact _ := rfl
  act _ := rfl

end Tamalean.Metatheory.SymbolRenaming
