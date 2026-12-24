module

public import Tamalean.Test.Probe.RenameAttacker
public meta import Lean.Elab.Command

/-!
# Probe: a model over its declared names, and the engine's model over its enumeration

Every signature whose function symbols have distinct names (`names_nodup`, decided at the model)
has a twin whose symbols are those names (`nameSig`): the subtype of the declared names, with the
same facts and actions.  The two are related by renaming both ways (`toNames`, `ofNames`), which
undo each other, so a model and its twin mean the same (`dy_holds_iff`, `dy_sat_iff`).  This is
the bijection case: the specification's symbols are only the names the model declares.

`#emit_reduced` stands for the frontend: it writes a value out in full, as the frontend would print
the model over names.
-/

@[expose] public section

namespace Tamalean.Test.Probe.Rename

open Tamalean.Spec

variable (Sig : GProtocolSignature)

/-- The names of a signature's function symbols. -/
def names : List String := Sig.funSymbols.map Sig.funName

/-- A declared name. -/
abbrev NameSym : Type := {s : String // s ∈ names Sig}

theorem find?_isSome (n : NameSym Sig) :
    (Sig.funSymbols.find? (fun f => Sig.funName f == n.val)).isSome := by
  obtain ⟨f, hf, hfn⟩ := List.mem_map.1 n.2
  exact List.find?_isSome.2 ⟨f, hf, by simp [hfn]⟩

/-- The symbol of a declared name. -/
def symOf (n : NameSym Sig) : Sig.FunSym :=
  (Sig.funSymbols.find? (fun f => Sig.funName f == n.val)).get (find?_isSome Sig n)

theorem funName_symOf (n : NameSym Sig) : Sig.funName (symOf Sig n) = n.val := by
  have h := List.find?_some (Option.eq_some_of_isSome (find?_isSome Sig n))
  simpa [symOf] using h

/-- **The signature over the declared names**, with the same facts and actions. -/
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

/-- **From the enumeration to the names.** -/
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

/-- **From the names to the enumeration.** -/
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

/-- **A model and its twin over names: the same all-traces lemmas.** -/
theorem names_holds_iff (h : (names Sig).Nodup) (M : DYModel Sig) (φ : TraceFormula Sig) :
    (rnDYModel (toNames h) M).Holds (rnFormula (toNames h) φ) ↔ M.Holds φ :=
  dy_holds_iff _ (ofNames_toNames h) (toNames_ofNames h) M φ

/-- **A model and its twin over names: the same exists-trace lemmas.** -/
theorem names_sat_iff (h : (names Sig).Nodup) (M : DYModel Sig) (ψ : TraceFormula Sig) :
    (rnDYModel (toNames h) M).Sat (rnFormula (toNames h) ψ) ↔ M.Sat ψ :=
  dy_sat_iff _ (ofNames_toNames h) (toNames_ofNames h) M ψ

/-! ## Writing a value out, as the frontend would -/

open Lean Meta in
/-- A declared name `⟨s, _⟩` with its membership proved by position, `(names Sig)[i] ∈ names Sig`,
as the frontend would print it: no string is compared. -/
meta def byPosition (e : Expr) : MetaM TransformStep := do
  let .lit (.strVal s) := e.getArg! 2 | return .continue
  let .lam _ _ body _ := e.getArg! 1 | return .continue
  let l := body.getArg! 3
  if !e.isAppOfArity ``Subtype.mk 4 || !body.isAppOfArity ``Membership.mem 5 || l.hasLooseBVars then
    return .continue
  let rec lits : Expr → List String
    | .app (.app (.app (.const ``List.cons _) _) (.lit (.strVal x))) tl => x :: lits tl
    | _ => []
  let some i := (lits (← withTransparency .all <| reduce l)).idxOf? s | return .continue
  let h ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, ← mkAppM ``List.length #[l]])
  let prf ← mkAppOptM ``List.getElem_mem #[none, l, mkNatLit i, h]
  return .done (mkAppN e.getAppFn #[e.getArg! 0, e.getArg! 1, e.getArg! 2, prf])

open Lean Elab Command Meta in
/-- `#emit_reduced n : T := v` declares `n : T` as `v` written out in full, as the frontend would
print it: declared names with their membership by position, other proofs and types kept. -/
elab "#emit_reduced " id:ident " : " ty:term " := " val:term : command => do
  let fullName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let tyE ← Term.elabType ty
    let v ← Term.elabTermEnsuringType val tyE
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    let r ← withTransparency .all <| reduce v (skipTypes := true) (skipProofs := true)
    let r ← transform r (post := fun e =>
      if e.isAppOfArity ``Subtype.mk 4 then byPosition e else return .continue)
    let zero (e : Expr) : Expr := e.replaceLevel fun l => if l.isMVar then some Level.zero else none
    let tyE := zero (← instantiateMVars tyE)
    let r := zero (← instantiateMVars r)
    addDecl (Declaration.defnDecl (mkDefinitionValEx fullName [] tyE r .abbrev .safe []))

open Lean Elab Command Meta in
/-- `#emit_formula n := L` declares `n` as the formula of the lemma statement `L`
(`M.Holds φ` or `M.Sat φ`), as the frontend states it. -/
elab "#emit_formula " id:ident " := " c:ident : command => do
  let fullName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let cn ← realizeGlobalConstNoOverloadWithInfo c
    let some val := ((← getEnv).find? cn).bind (·.value?) | throwError "{cn} has no value"
    let φ := val.getAppArgs.back!
    addDecl (Declaration.defnDecl
      (mkDefinitionValEx fullName [] (← inferType φ) φ .abbrev .safe []))

end Tamalean.Test.Probe.Rename
