module

public import Tamalean.Spec.Model.Rule
public import Tamalean.Spec.Model.Equations

/-!
# Renaming a signature's symbols

A map of protocol signatures (`SigMap`) sends function, fact and action symbols to those of
another signature, keeping arities, function symbols' names and facts' persistence.  Terms, facts,
actions, side conditions, rules and equations are renamed along it.  A model uses it to carry its
theories' equations and attacker rules into its own signature (`Model.equations`,
`TextbookAttacker.rules`).
-/

@[expose] public section

namespace Tamalean.Spec

/-- **A map of protocol signatures**: function, fact and action symbols, with the arities, the
function symbols' names and the facts' persistence kept. -/
structure SigMap (Sig₁ Sig₂ : GProtocolSignature) where
  /-- the function symbols' images -/
  fn : Sig₁.FunSym → Sig₂.FunSym
  /-- the fact symbols' images -/
  fact : Sig₁.FactSym → Sig₂.FactSym
  /-- the action symbols' images -/
  act : Sig₁.ActionSym → Sig₂.ActionSym
  fn_arity : ∀ f, Sig₂.funArity (fn f) = Sig₁.funArity f
  fn_name : ∀ f, Sig₂.funName (fn f) = Sig₁.funName f
  fact_arity : ∀ s, Sig₂.factArity (fact s) = Sig₁.factArity s
  fact_persistent : ∀ s, Sig₂.persistent (fact s) = Sig₁.persistent s
  act_arity : ∀ a, Sig₂.actionArity (act a) = Sig₁.actionArity a

namespace GTerm

mutual

/-- The term with each function symbol `f` replaced by `ρ f`. -/
def rename {T₁ T₂ : GTermSignature} {V : Type} (ρ : T₁.FunSym → T₂.FunSym) :
    GTerm T₁ V → GTerm T₂ V
  | .metaVar x => .metaVar x
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func (ρ f) (renameList ρ args)

def renameList {T₁ T₂ : GTermSignature} {V : Type} (ρ : T₁.FunSym → T₂.FunSym) :
    List (GTerm T₁ V) → List (GTerm T₂ V)
  | [] => []
  | p :: ps => rename ρ p :: renameList ρ ps

end

end GTerm

/-- Equations with each function symbol `f` replaced by `ρ f`. -/
def Equations.rename {T₁ T₂ : GTermSignature} (ρ : T₁.FunSym → T₂.FunSym) (E : Equations T₁) :
    Equations T₂ :=
  E.map fun e => (e.1.rename ρ, e.2.rename ρ)

variable {Sig₁ Sig₂ : GProtocolSignature} {V : Type} (m : SigMap Sig₁ Sig₂)

/-- A fact with its symbols renamed along `m`. -/
def GFact.rename : GFact Sig₁ V → GFact Sig₂ V
  | .In t => .In (t.rename m.fn)
  | .Out t => .Out (t.rename m.fn)
  | .Fr t => .Fr (t.rename m.fn)
  | .KD t => .KD (t.rename m.fn)
  | .KU t => .KU (t.rename m.fn)
  | .K t => .K (t.rename m.fn)
  | .ProtoFact s args => .ProtoFact (m.fact s) (args.map (·.rename m.fn))

/-- An action with its symbols renamed along `m`. -/
def GAction.rename : GAction Sig₁ V → GAction Sig₂ V
  | .Fresh t => .Fresh (t.rename m.fn)
  | .K t => .K (t.rename m.fn)
  | .KU t => .KU (t.rename m.fn)
  | .ProtoAction a args => .ProtoAction (m.act a) (args.map (·.rename m.fn))

/-- A side condition with its symbols renamed along `m`. -/
def GTermCondition.rename :
    GTermCondition Sig₁.toGTermSignature → GTermCondition Sig₂.toGTermSignature
  | .isFresh t => .isFresh (t.rename m.fn)
  | .isConst t => .isConst (t.rename m.fn)

/-- A rule with its symbols renamed along `m`: same name, parameters and shape. -/
def GProtocolRule.rename (r : GProtocolRule Sig₁) : GProtocolRule Sig₂ where
  name := r.name
  params := r.params
  premises := r.premises.map (GFact.rename m)
  actions := r.actions.map (GAction.rename m)
  conclusions := r.conclusions.map (GFact.rename m)
  sideConditions := r.sideConditions.map (GTermCondition.rename m)

end Tamalean.Spec
