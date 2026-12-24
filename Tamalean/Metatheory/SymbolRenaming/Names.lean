module

public import Tamalean.Metatheory.SymbolRenaming.Attacker

/-!
# A signature's twin over its symbols' names

Every signature whose function symbols have distinct names has a twin whose function symbols are
those names (`nameSig`): the names as a subtype, with the same facts and actions.  The two are
related by renaming both ways (`toNames`, `ofNames`), and the maps undo each other
(`ofNames_toNames`, `toNames_ofNames`), so a model over the names and the model over the
signature's own symbols that renames to it have the same lemmas (`ModelIso`).
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec

variable (Sig : GProtocolSignature)

/-- The names of a signature's function symbols. -/
def names : List String := Sig.funSymbols.map Sig.funName

/-- A name of one of the signature's function symbols. -/
abbrev NameSym : Type := {s : String // s ∈ names Sig}

theorem find?_isSome (n : NameSym Sig) :
    (Sig.funSymbols.find? (fun f => Sig.funName f == n.val)).isSome := by
  obtain ⟨f, hf, hfn⟩ := List.mem_map.1 n.2
  exact List.find?_isSome.2 ⟨f, hf, by simp [hfn]⟩

/-- The function symbol with this name. -/
def symOf (n : NameSym Sig) : Sig.FunSym :=
  (Sig.funSymbols.find? (fun f => Sig.funName f == n.val)).get (find?_isSome Sig n)

theorem funName_symOf (n : NameSym Sig) : Sig.funName (symOf Sig n) = n.val := by
  have h := List.find?_some (Option.eq_some_of_isSome (find?_isSome Sig n))
  simpa [symOf] using h

/-- **The signature over the names**, with the same facts and actions. -/
def nameSig : GProtocolSignature where
  FunSym := NameSym Sig
  funArity n := Sig.funArity (symOf Sig n)
  funName n := n.val
  deqFun := inferInstance
  funSymbols := (names Sig).attach
  funSymbols_complete n := List.mem_attach _ n
  ActionSym := Sig.ActionSym
  actionArity := Sig.actionArity
  actionName := Sig.actionName
  deqAction := Sig.deqAction
  FactSym := Sig.FactSym
  factArity := Sig.factArity
  persistent := Sig.persistent
  factName := Sig.factName
  deqFact := Sig.deqFact

variable {Sig}

theorem inj_of_nodup (h : (names Sig).Nodup) (f g : Sig.FunSym)
    (hfg : Sig.funName f = Sig.funName g) : f = g :=
  List.inj_on_of_nodup_map h (Sig.funSymbols_complete f) (Sig.funSymbols_complete g) hfg

/-- **From the symbols to their names.** -/
def toNames (h : (names Sig).Nodup) : SigMap Sig (nameSig Sig) where
  fn f := ⟨Sig.funName f, List.mem_map_of_mem (Sig.funSymbols_complete f)⟩
  fact s := s
  act a := a
  fn_arity f := by
    show Sig.funArity (symOf Sig _) = _
    rw [inj_of_nodup h (symOf Sig _) f (funName_symOf Sig _)]
  fn_name _ := rfl
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

/-- **From the names to the symbols.** -/
def ofNames : SigMap (nameSig Sig) Sig where
  fn := symOf Sig
  fact s := s
  act a := a
  fn_arity _ := rfl
  fn_name n := funName_symOf Sig n
  fact_arity _ := rfl
  fact_persistent _ := rfl
  act_arity _ := rfl

theorem ofNames_toNames (h : (names Sig).Nodup) : (ofNames (Sig := Sig)).LeftInv (toNames h) where
  fn f := inj_of_nodup h _ f (funName_symOf Sig _)
  fact _ := rfl
  act _ := rfl

theorem toNames_ofNames (h : (names Sig).Nodup) : (toNames h).LeftInv (ofNames (Sig := Sig)) where
  fn n := Subtype.ext (funName_symOf Sig n)
  fact _ := rfl
  act _ := rfl

end Tamalean.Metatheory.SymbolRenaming
