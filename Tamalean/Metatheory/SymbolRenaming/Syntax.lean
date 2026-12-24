module

public import Tamalean.Spec.Statements

/-!
# Renaming a signature's symbols: the syntax

A map of protocol signatures (`SigMap`) sends function, fact and action symbols to those of
another signature, keeping arities, function symbols' names and facts' persistence.  Renaming
along it is defined on terms, facts, actions, side conditions, rules, equations and formulas, and
commutes with instantiation, variables, well-formedness and rule validity.  A map with a left
inverse (`SigMap.LeftInv`) renames back.
-/

@[expose] public section

namespace Tamalean.Metatheory.SymbolRenaming

open Tamalean.Spec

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

/-- `m'` undoes `m`. -/
structure SigMap.LeftInv {Sig₁ Sig₂ : GProtocolSignature} (m' : SigMap Sig₂ Sig₁)
    (m : SigMap Sig₁ Sig₂) : Prop where
  fn : ∀ f, m'.fn (m.fn f) = f
  fact : ∀ s, m'.fact (m.fact s) = s
  act : ∀ a, m'.act (m.act a) = a

variable {Sig₁ Sig₂ : GProtocolSignature} {V W : Type}

/-! ## Terms -/

/-- `List.all` of two predicates that agree on the list. -/
theorem allCongr {α : Type _} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

section Terms
variable {T₁ T₂ : GTermSignature}

mutual
/-- A term with each function symbol renamed. -/
def term (ρ : T₁.FunSym → T₂.FunSym) : GTerm T₁ V → GTerm T₂ V
  | .metaVar x => .metaVar x
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func (ρ f) (terms ρ args)

def terms (ρ : T₁.FunSym → T₂.FunSym) : List (GTerm T₁ V) → List (GTerm T₂ V)
  | [] => []
  | p :: ps => term ρ p :: terms ρ ps
end

@[simp] theorem terms_eq (ρ : T₁.FunSym → T₂.FunSym) (ps : List (GTerm T₁ V)) :
    terms ρ ps = ps.map (term ρ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [terms, ih]

@[simp] theorem term_metaVar (ρ : T₁.FunSym → T₂.FunSym) (x : V) :
    term ρ (.metaVar x : GTerm T₁ V) = .metaVar x := rfl
@[simp] theorem term_fresh (ρ : T₁.FunSym → T₂.FunSym) (n : Nat) :
    term ρ (.fresh n : GTerm T₁ V) = .fresh n := rfl
@[simp] theorem term_const (ρ : T₁.FunSym → T₂.FunSym) (s : String) :
    term ρ (.const s : GTerm T₁ V) = .const s := rfl
@[simp] theorem term_func (ρ : T₁.FunSym → T₂.FunSym) (f : T₁.FunSym) (args : List (GTerm T₁ V)) :
    term ρ (.func f args) = .func (ρ f) (args.map (term ρ)) := by
  simp [term]

mutual
/-- Induction over terms with any variables: the `func` case gets every argument's hypothesis. -/
theorem termInd {motive : GTerm T₁ V → Prop}
    (metaVar : ∀ x, motive (.metaVar x)) (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ a ∈ args, motive a) → motive (.func f args)) :
    (t : GTerm T₁ V) → motive t
  | .metaVar x => metaVar x
  | .fresh n => fresh n
  | .const s => const s
  | .func f args => func f args (termIndList metaVar fresh const func args)

theorem termIndList {motive : GTerm T₁ V → Prop}
    (metaVar : ∀ x, motive (.metaVar x)) (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ a ∈ args, motive a) → motive (.func f args)) :
    (ts : List (GTerm T₁ V)) → ∀ a ∈ ts, motive a
  | [], _, ha => nomatch ha
  | t :: ts, a, ha =>
    match List.mem_cons.mp ha with
    | Or.inl heq => heq ▸ termInd metaVar fresh const func t
    | Or.inr hmem => termIndList metaVar fresh const func ts a hmem
end

theorem eval_func' (f : T₁.FunSym) (args : List (GTerm T₁ V)) (σ : V → GTerm T₁ W) :
    (GTerm.func f args).eval σ = .func f (args.map (·.eval σ)) := by
  rw [show (GTerm.func f args).eval σ = .func f (GTerm.evalList args σ) from rfl,
    GTermPattern.evalList_eq]

/-- Renaming commutes with instantiation. -/
theorem term_eval (ρ : T₁.FunSym → T₂.FunSym) (σ : V → GTerm T₁ W) (p : GTerm T₁ V) :
    term ρ (p.eval σ) = (term ρ p).eval (fun x => term ρ (σ x)) := by
  induction p using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [eval_func', term_func, term_func, eval_func']
    simp only [List.map_map, Function.comp_def, GTerm.func.injEq, true_and]
    exact List.map_congr_left ih

/-- Renaming twice is renaming by the composite. -/
theorem term_term {T₃ : GTermSignature} (ρ : T₁.FunSym → T₂.FunSym) (ρ' : T₂.FunSym → T₃.FunSym)
    (t : GTerm T₁ V) : term ρ' (term ρ t) = term (fun f => ρ' (ρ f)) t := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [term_func, List.map_map, Function.comp_def, GTerm.func.injEq, true_and]
    exact List.map_congr_left ih

theorem term_id (t : GTerm T₁ V) : term (fun f => f) t = t := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [term_func, GTerm.func.injEq, true_and]
    exact (List.map_congr_left ih).trans (List.map_id' _)

theorem term_leftInv {ρ : T₁.FunSym → T₂.FunSym} {ρ' : T₂.FunSym → T₁.FunSym}
    (h : ∀ f, ρ' (ρ f) = f) (t : GTerm T₁ V) : term ρ' (term ρ t) = t := by
  rw [term_term]; simp only [h]; exact term_id t

theorem metas_term (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁ V) : (term ρ t).metas = t.metas := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [term_func, GTermPattern.metas_func, List.flatMap_map]
    exact List.flatMap_congr ih

theorem wellFormed_term (ρ : T₁.FunSym → T₂.FunSym)
    (har : ∀ f, T₂.funArity (ρ f) = T₁.funArity f) (t : GTerm T₁ V) :
    (term ρ t).wellFormed = t.wellFormed := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [term_func, GTermPattern.wellFormed_func, List.length_map, har, List.all_map,
      Function.comp_def]
    congr 1
    exact allCongr ih

theorem isFresh_term (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁) :
    (term ρ t).IsFresh ↔ t.IsFresh := by
  cases t <;> exact Iff.rfl

theorem isConst_term (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁) :
    (term ρ t).IsConst ↔ t.IsConst := by
  cases t <;> exact Iff.rfl

end Terms

/-! ## Facts, actions, side conditions -/

section Facts
variable (m : SigMap Sig₁ Sig₂)

/-- A fact with its symbols renamed. -/
def fact : GFact Sig₁ V → GFact Sig₂ V
  | .In t => .In (term m.fn t)
  | .Out t => .Out (term m.fn t)
  | .Fr t => .Fr (term m.fn t)
  | .KD t => .KD (term m.fn t)
  | .KU t => .KU (term m.fn t)
  | .K t => .K (term m.fn t)
  | .ProtoFact s args => .ProtoFact (m.fact s) (args.map (term m.fn))

/-- An action with its symbols renamed. -/
def action : GAction Sig₁ V → GAction Sig₂ V
  | .Fresh t => .Fresh (term m.fn t)
  | .K t => .K (term m.fn t)
  | .KU t => .KU (term m.fn t)
  | .ProtoAction a args => .ProtoAction (m.act a) (args.map (term m.fn))

/-- A side condition with its symbols renamed. -/
def sideCond : GTermCondition Sig₁.toGTermSignature → GTermCondition Sig₂.toGTermSignature
  | .isFresh t => .isFresh (term m.fn t)
  | .isConst t => .isConst (term m.fn t)

theorem fact_eval (σ : V → GTerm Sig₁.toGTermSignature W) (F : GFact Sig₁ V) :
    fact m (F.eval σ) = (fact m F).eval (fun x => term m.fn (σ x)) := by
  cases F <;> simp [fact, GFact.eval, term_eval, List.map_map, Function.comp_def]

theorem action_eval (σ : V → GTerm Sig₁.toGTermSignature W) (A : GAction Sig₁ V) :
    action m (A.eval σ) = (action m A).eval (fun x => term m.fn (σ x)) := by
  cases A <;> simp [action, GAction.eval, term_eval, List.map_map, Function.comp_def]

theorem isPersistent_fact (F : GFact Sig₁ V) : (fact m F).isPersistent = F.isPersistent := by
  cases F <;> simp [fact, GFact.isPersistent, m.fact_persistent]

theorem metas_fact (F : GFact Sig₁ V) : (fact m F).metas = F.metas := by
  cases F <;> simp [fact, GFact.metas, metas_term, List.flatMap_map]

theorem metas_action (A : GAction Sig₁ V) : (action m A).metas = A.metas := by
  cases A <;> simp [action, GAction.metas, metas_term, List.flatMap_map]

theorem wellFormed_fact (F : GFact Sig₁ V) : (fact m F).wellFormed = F.wellFormed := by
  cases F <;> simp [fact, GFact.wellFormed, wellFormed_term _ m.fn_arity, m.fact_arity,
    List.all_map, Function.comp_def]

theorem wellFormed_action (A : GAction Sig₁ V) : (action m A).wellFormed = A.wellFormed := by
  cases A <;> simp [action, GAction.wellFormed, wellFormed_term _ m.fn_arity, m.act_arity,
    List.all_map, Function.comp_def]

theorem fact_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (F : GFact Sig₁ V) :
    fact m' (fact m F) = F := by
  cases F <;> simp [fact, term_leftInv h.fn, h.fact, List.map_map, Function.comp_def]

theorem action_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (A : GAction Sig₁ V) :
    action m' (action m A) = A := by
  cases A <;> simp [action, term_leftInv h.fn, h.act, List.map_map, Function.comp_def]

theorem sideCond_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (c : GTermCondition Sig₁.toGTermSignature) : sideCond m' (sideCond m c) = c := by
  cases c <;> simp [sideCond, term_leftInv h.fn]

end Facts

/-! ## Rules -/

section Rules
variable (m : SigMap Sig₁ Sig₂)

/-- A rule with its symbols renamed: same name, parameters and shape. -/
def protocolRule (r : GProtocolRule Sig₁) : GProtocolRule Sig₂ where
  name := r.name
  params := r.params
  premises := r.premises.map (fact m)
  actions := r.actions.map (action m)
  conclusions := r.conclusions.map (fact m)
  sideConditions := r.sideConditions.map (sideCond m)

/-- **Renaming keeps a rule's validity**, for each role. -/
theorem valid_protocolRule (r : GProtocolRule Sig₁) (role : RuleRole) :
    (protocolRule m r).valid role = r.valid role := by
  have hmetas : (protocolRule m r).metas = r.metas := by
    simp only [GProtocolRule.metas, protocolRule, List.flatMap_map]
    congr 1; congr 1; congr 1
    · exact List.flatMap_congr fun F _ => metas_fact m F
    · exact List.flatMap_congr fun A _ => metas_action m A
    · exact List.flatMap_congr fun F _ => metas_fact m F
    · exact List.flatMap_congr fun c _ => by
        cases c <;> simp [sideCond, GTermCondition.metas, metas_term]
  have hscoped : (protocolRule m r).wellScoped = r.wellScoped := by
    simp only [GProtocolRule.wellScoped, hmetas]; rfl
  have hformed : (protocolRule m r).wellFormed = r.wellFormed := by
    simp only [GProtocolRule.wellFormed, protocolRule, List.all_map, Function.comp_def,
      wellFormed_fact, wellFormed_action]
    congr 1
    apply allCongr
    intro c _
    cases c <;> simp [sideCond, GTermCondition.wellFormed, wellFormed_term _ m.fn_arity]
  have hprem : (protocolRule m r).premisesProtocolOnly = r.premisesProtocolOnly := by
    simp only [GProtocolRule.premisesProtocolOnly, protocolRule, List.all_map, Function.comp_def]
    apply allCongr; intro F _; cases F <;> rfl
  have hconc : (protocolRule m r).conclusionsProtocolOnly = r.conclusionsProtocolOnly := by
    simp only [GProtocolRule.conclusionsProtocolOnly, protocolRule, List.all_map, Function.comp_def]
    apply allCongr; intro F _; cases F <;> rfl
  have hact : (protocolRule m r).actionsProtocolOnly = r.actionsProtocolOnly := by
    simp only [GProtocolRule.actionsProtocolOnly, protocolRule, List.all_map, Function.comp_def]
    apply allCongr; intro A _; cases A <;> rfl
  have hside : (protocolRule m r).sidesOnVariables = r.sidesOnVariables := by
    simp only [GProtocolRule.sidesOnVariables, protocolRule, List.all_map, Function.comp_def]
    apply allCongr; intro c _
    rcases c with t | t <;> cases t <;> rfl
  simp only [GProtocolRule.valid, hscoped, hformed, hprem, hconc, hact, hside]

/-- A lawful rule with its symbols renamed. -/
def lawfulRule (r : GLawfulProtocolRule Sig₁) : GLawfulProtocolRule Sig₂ where
  rule := protocolRule m r.rule
  role := r.role
  valid := by rw [valid_protocolRule]; exact r.valid

theorem lawfulRule_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (r : GLawfulProtocolRule Sig₁) :
    lawfulRule m' (lawfulRule m r) = r := by
  rcases r with ⟨⟨name, params, prem, acts, concl, sides⟩, role, valid⟩
  simp only [lawfulRule, protocolRule, List.map_map, Function.comp_def, fact_leftInv m h,
    action_leftInv m h, sideCond_leftInv m h, List.map_id']

end Rules

/-! ## Equations and formulas -/

section EquationsFormulas
variable (m : SigMap Sig₁ Sig₂)

/-- An equation with its symbols renamed. -/
def equation (e : GTermPattern Sig₁.toGTermSignature × GTermPattern Sig₁.toGTermSignature) :
    GTermPattern Sig₂.toGTermSignature × GTermPattern Sig₂.toGTermSignature :=
  (term m.fn e.1, term m.fn e.2)

theorem equation_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (e : GTermPattern Sig₁.toGTermSignature × GTermPattern Sig₁.toGTermSignature) :
    equation m' (equation m e) = e := by
  simp [equation, term_leftInv h.fn]

/-- A formula with its symbols renamed. -/
def formula : TraceFormula Sig₁ → TraceFormula Sig₂
  | .tt => .tt
  | .ff => .ff
  | .action F i => .action (action m F) i
  | .tLt i j => .tLt i j
  | .tEq i j => .tEq i j
  | .mEq a b => .mEq (term m.fn a) (term m.fn b)
  | .neg ψ => .neg (formula ψ)
  | .and a b => .and (formula a) (formula b)
  | .or a b => .or (formula a) (formula b)
  | .imp a b => .imp (formula a) (formula b)
  | .allM s x ψ => .allM s x (formula ψ)
  | .exM s x ψ => .exM s x (formula ψ)
  | .allT i ψ => .allT i (formula ψ)
  | .exT i ψ => .exT i (formula ψ)

theorem formula_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (φ : TraceFormula Sig₁) :
    formula m' (formula m φ) = φ := by
  induction φ <;> simp_all [formula, action_leftInv m h, term_leftInv h.fn]

end EquationsFormulas

end Tamalean.Metatheory.SymbolRenaming
