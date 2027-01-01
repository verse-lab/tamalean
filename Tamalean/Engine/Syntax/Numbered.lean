module

public import Tamalean.Spec.Model.Signature

/-!
# A signature's twin over the positions of a list of its symbols

`numberedSig Sig syms` has as function symbols the positions in `syms`, a list of `Sig`'s function
symbols (`Fin syms.length`), each with the name and arity of the symbol there, and `Sig`'s facts
and actions.  Positions compare as numbers, by core's compiled equality, through a closure that
captures nothing (`deqFun`).  A model's twin is over a literal list of its symbols, so that a
position's name and arity are read off the list.  It is here, precompiled, because the compiled
search calls its functions; the renaming maps and their laws are in
`Tamalean/Metatheory/SymbolRenaming/Numbered.lean`.
-/

@[expose] public section

namespace Tamalean.Engine

open Tamalean.Spec

variable (Sig : GProtocolSignature) (syms : List Sig.FunSym)

/-- A position in the list `syms` of function symbols. -/
abbrev NumSym : Type := Fin syms.length

/-- **The signature over the positions of `syms`**: the symbol at a position gives its arity and
name; the facts and actions are the signature's. -/
@[implicit_reducible] def numberedSig : GProtocolSignature where
  FunSym := NumSym Sig syms
  funArity i := Sig.funArity syms[i]
  funName i := Sig.funName syms[i]
  -- applied, so that it compiles to one closure that captures nothing, which Lean marks
  -- persistent: threads share it with no reference count (`instDecidableEqFin _` is a closure
  -- built at each evaluation)
  deqFun i j := instDecidableEqFin _ i j
  -- each position with a proof the kernel checks by one comparison (`List.finRange`'s proofs are
  -- chains as long as the list, which every literal holding a position would carry)
  funSymbols := (List.range syms.length).filterMap fun i =>
    if h : i < syms.length then some ⟨i, h⟩ else none
  funSymbols_complete i := List.mem_filterMap.2 ⟨i.1, List.mem_range.2 i.2, dite_eq_left i.2⟩
  ActionSym := Sig.ActionSym
  actionArity := Sig.actionArity
  actionName := Sig.actionName
  deqAction := Sig.deqAction
  FactSym := Sig.FactSym
  factArity := Sig.factArity
  persistent := Sig.persistent
  factName := Sig.factName
  deqFact := Sig.deqFact

/-- The first position of a function symbol in `syms`, which lists every symbol. -/
def position (h : ∀ f, f ∈ syms) (f : Sig.FunSym) : NumSym Sig syms :=
  ⟨syms.idxOf f, List.idxOf_lt_length_of_mem (h f)⟩

theorem getElem_position (h : ∀ f, f ∈ syms) (f : Sig.FunSym) :
    syms[position Sig syms h f] = f :=
  List.getElem_idxOf _

end Tamalean.Engine
