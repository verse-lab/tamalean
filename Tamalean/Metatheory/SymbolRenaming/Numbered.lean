module

public import Tamalean.Metatheory.SymbolRenaming.Attacker
public import Tamalean.Engine.Syntax.Numbered

/-!
# Renaming between a signature and its twin over positions

Over a list `syms` of every function symbol, a symbol goes to its first position (`toNumbered`), a
position to the symbol there (`ofNumbered`), both maps of signatures to and from
`numberedSig Sig syms`.  `ofNumbered` undoes `toNumbered` always (`ofNumbered_toNumbered`), and the
converse holds when `syms` has no duplicates (`toNumbered_ofNumbered`), as a model's signature's
list has not (`nodup_funSymbols_sig`); so rules modulo equations and their numbered twins have the
same lemmas (`Iso`, `iso_of`).  Rules and formulas written over the twin that rename back to a
model's are the model's renamed to positions (`map_rename_toNumbered`, `map_formula_toNumbered`).
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec Tamalean.Engine

variable {Sig : GProtocolSignature} (syms : List Sig.FunSym)

/-- **From the symbols to their positions** in `syms`, which lists every symbol. -/
def toNumbered (h : ∀ f, f ∈ syms) : SigMap Sig (numberedSig Sig syms) where
  fn := position Sig syms h
  fact s := s
  act a := a
  fn_arity f := congrArg Sig.funArity (getElem_position Sig syms h f)
  fn_name f := congrArg Sig.funName (getElem_position Sig syms h f)
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

/-- **From the positions to the symbols there.** -/
def ofNumbered : SigMap (numberedSig Sig syms) Sig where
  fn (i : NumSym Sig syms) := syms[i]
  fact s := s
  act a := a
  fn_arity _ := rfl
  fn_name _ := rfl
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

variable {syms}

theorem ofNumbered_toNumbered (h : ∀ f, f ∈ syms) : (ofNumbered syms).LeftInv (toNumbered syms h) where
  fn f := getElem_position Sig syms h f
  fact _ := rfl
  act _ := rfl

theorem toNumbered_ofNumbered (h : ∀ f, f ∈ syms) (hnd : syms.Nodup) :
    (toNumbered syms h).LeftInv (ofNumbered syms) where
  fn (i : NumSym Sig syms) := Fin.ext (List.Nodup.idxOf_getElem hnd i i.2)
  fact _ := rfl
  act _ := rfl

/-- The signature's own list lists every symbol. -/
theorem mem_of_eq_funSymbols (hs : syms = Sig.funSymbols) (f : Sig.FunSym) : f ∈ syms :=
  hs ▸ Sig.funSymbols_complete f

/-- Rules over the twin that rename back to `P` are `P` renamed to positions. -/
theorem map_rename_toNumbered (h : ∀ f, f ∈ syms) (hnd : syms.Nodup)
    {P : List (GLawfulProtocolRule Sig)} {P' : List (GLawfulProtocolRule (numberedSig Sig syms))}
    (hP : P = P'.map (·.rename (ofNumbered syms))) : P.map (·.rename (toNumbered syms h)) = P' := by
  rw [hP, List.map_map]
  exact (List.map_congr_left fun r _ =>
    lawfulRule_leftInv _ (toNumbered_ofNumbered h hnd) r).trans (List.map_id' P')

/-- Formulas over the twin that rename back to `Φ` are `Φ` renamed to positions. -/
theorem map_formula_toNumbered (h : ∀ f, f ∈ syms) (hnd : syms.Nodup)
    {Φ : List (TraceFormula Sig)} {Φ' : List (TraceFormula (numberedSig Sig syms))}
    (hΦ : Φ = Φ'.map (formula (ofNumbered syms))) : Φ.map (formula (toNumbered syms h)) = Φ' := by
  rw [hΦ, List.map_map]
  exact (List.map_congr_left fun φ _ =>
    formula_leftInv _ (toNumbered_ofNumbered h hnd) φ).trans (List.map_id' Φ')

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
