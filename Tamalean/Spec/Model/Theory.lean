module

public import Tamalean.Spec.Model.Rename
public import Tamalean.Spec.Model.Proofs.Rename

/-!
# Declarations and theories

A function symbol is its declaration (`Decl`): a name and an arity, as in Tamarin.  A theory
declares its symbols and states its equations and attacker rules over them (`Theory`): some
theories cannot be stated by equations alone (multiset brings a rule that takes a union apart,
`Theories.Multiset.takeApart`).  A model's symbols are its theories' declarations
(`Model.decls`), and its signature has them with its facts and actions (`Model.sig`).  Equal
declarations are one symbol: signing's and asymmetric encryption's `⟨"pk", 1⟩`.  A theory's
symbol is the same declaration in a model that has the theory (`Theory.embed`).
-/

@[expose] public section

namespace Tamalean.Spec

/-- **A declaration**: a function symbol's name and arity. -/
structure Decl where
  name : String
  arity : Nat
  deriving DecidableEq

namespace Decl

/-- The term signature of the declarations `ds`: a symbol is one of them, with a proof, and
`funSymbols` lists each symbol once. -/
@[implicit_reducible] def tsig (ds : List Decl) : GTermSignature where
  FunSym := {d : Decl // d ∈ ds}
  funArity d := d.1.arity
  funName d := d.1.name
  funSymbols := ds.attach.eraseDups
  funSymbols_complete d := List.mem_eraseDups.2 (List.mem_attach ds d)

/-- The protocol signature of the declarations `ds`, with the facts and actions `FA`.  It unfolds
where implicit arguments are checked (as `Model.sig` does), so `FA`'s symbols have its types. -/
@[implicit_reducible] def sig (ds : List Decl) (FA : FASig) : GProtocolSignature where
  toGActionSignature :=
    { toGTermSignature := tsig ds
      ActionSym := FA.ActionSym
      actionArity := FA.actionArity
      actionName := FA.actionName
      deqAction := FA.deqAction }
  FactSym := FA.FactSym
  factArity := FA.factArity
  persistent := FA.persistent
  factName := FA.factName
  deqFact := FA.deqFact

/-- The declaration `d` as a symbol of `ds`. -/
abbrev sym {ds : List Decl} (d : Decl) (h : d ∈ ds := by decide) : (tsig ds).FunSym := ⟨d, h⟩

/-- **One arity per name**: two of the declarations with one name have one arity, as Tamarin
requires. -/
def oneArityPerName (ds : List Decl) : Bool :=
  ds.all fun d => ds.all fun d' => d.name != d'.name || d.arity == d'.arity

end Decl

/-- **A theory**: its declarations, its equations and its attacker rules over them. -/
structure Theory where
  /-- the declared symbols -/
  decls : List Decl
  /-- the equations -/
  equations : Equations (Decl.tsig decls)
  /-- the attacker rules the theory brings; none by default -/
  attackerRules : List (GLawfulProtocolRule (Decl.sig decls FASig.none)) := []

/-- A lawful rule with its symbols renamed along `m`. -/
def GLawfulProtocolRule.rename {Sig₁ Sig₂ : GProtocolSignature} (m : SigMap Sig₁ Sig₂)
    (r : GLawfulProtocolRule Sig₁) : GLawfulProtocolRule Sig₂ where
  rule := r.rule.rename m
  role := r.role
  valid := by rw [GProtocolRule.valid_rename]; exact r.valid

/-- **A model's declarations**: its theories', in the order of the theory list. -/
def Model.decls (theories : List Theory) : List Decl := theories.flatMap (·.decls)

/-- **A model's signature**: a symbol is one of its declarations, with a proof; its name and
arity are the declaration's.  Facts and actions (`FA`) are the model's own. -/
@[implicit_reducible] def Model.sig (theories : List Theory) (FA : FASig) : GProtocolSignature :=
  Decl.sig (Model.decls theories) FA

/-- **A theory's symbols in a model with it**: each the same declaration. -/
def Theory.embed {theories : List Theory} (FA : FASig) {T : Theory} (hT : T ∈ theories) :
    SigMap (Decl.sig T.decls FASig.none) (Model.sig theories FA) where
  fn d := ⟨d.1, List.mem_flatMap.2 ⟨T, hT, d.2⟩⟩
  fact e := nomatch e
  act e := nomatch e
  fn_arity _ := rfl
  fn_name _ := rfl
  fact_arity e := nomatch e
  fact_persistent e := nomatch e
  act_arity e := nomatch e

end Tamalean.Spec
