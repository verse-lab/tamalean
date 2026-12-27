module

public import Tamalean.Metatheory.SymbolRenaming.Attacker
public import Tamalean.Engine.Syntax.Numbered

/-!
# Renaming between a signature and its twin over positions

A symbol goes to its first position (`toNumbered`), a position to the symbol there
(`ofNumbered`), both maps of signatures to and from `numberedSig Sig`.  `ofNumbered` undoes
`toNumbered` always (`ofNumbered_toNumbered`), and the converse holds when the list of function
symbols has no duplicates (`toNumbered_ofNumbered`), as a model's signature's has not
(`nodup_funSymbols_sig`); so rules modulo equations and their numbered twins have the same lemmas
(`Iso`, `iso_of`).
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec Tamalean.Engine

variable {Sig : GProtocolSignature}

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

/-- A list without its duplicates has none. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: as =>
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine List.nodup_cons.2 ⟨fun h => ?_, nodup_eraseDups _⟩
    simpa using (List.mem_filter.1 (List.mem_eraseDups.1 h)).2
termination_by l.length

/-- A model's signature lists each of its symbols once. -/
theorem nodup_funSymbols_sig (ds : List Decl) (FA : FASig) : (Decl.sig ds FA).funSymbols.Nodup :=
  @nodup_eraseDups _ Subtype.instBEq inferInstance _

end Tamalean.Metatheory.SymbolRenaming
