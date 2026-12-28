module

public import Tamalean.Spec.Model.Signature

/-!
# A signature's twin over its symbols' positions

`numberedSig Sig` has as function symbols the positions in `Sig.funSymbols`
(`Fin Sig.funSymbols.length`), each with the name and arity of the symbol there, and `Sig`'s facts
and actions.  Positions compare as numbers, by core's compiled equality.  It is here, precompiled,
because the compiled search calls its functions; the renaming maps and their laws are in
`Tamalean/Metatheory/SymbolRenaming/Numbered.lean`.
-/

@[expose] public section

namespace Tamalean.Engine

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
  deqFun := instDecidableEqFin _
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

end Tamalean.Engine
