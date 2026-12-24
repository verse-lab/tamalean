module

public import Tamalean.Spec.Statements

/-!
# Probe: renaming a model's symbols — the syntax

A map of signatures (`SigMap`) sends function, fact and action symbols of one protocol signature
to another, keeping arities, names of function symbols and persistence.  Renaming by it is defined
on terms, facts, actions, side conditions, rules, equations, formulas, theories and models, and
commutes with instantiation, variables, well-formedness and rule validity.  A map with an inverse
(`SigMap.LeftInv`) renames back.
-/

@[expose] public section

namespace Tamalean.Test.Probe.Rename

open Tamalean.Spec

/-- **A map of protocol signatures**: function, fact and action symbols, with the arities, the
function symbols' names and the facts' persistence kept. -/
structure SigMap (Sig₁ Sig₂ : GProtocolSignature) where
  fn : Sig₁.FunSym → Sig₂.FunSym
  fact : Sig₁.FactSym → Sig₂.FactSym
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
def rn (ρ : T₁.FunSym → T₂.FunSym) : GTerm T₁ V → GTerm T₂ V
  | .metaVar x => .metaVar x
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => .func (ρ f) (rnList ρ args)

def rnList (ρ : T₁.FunSym → T₂.FunSym) : List (GTerm T₁ V) → List (GTerm T₂ V)
  | [] => []
  | p :: ps => rn ρ p :: rnList ρ ps
end

@[simp] theorem rnList_eq (ρ : T₁.FunSym → T₂.FunSym) (ps : List (GTerm T₁ V)) :
    rnList ρ ps = ps.map (rn ρ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [rnList, ih]

@[simp] theorem rn_metaVar (ρ : T₁.FunSym → T₂.FunSym) (x : V) :
    rn ρ (.metaVar x : GTerm T₁ V) = .metaVar x := rfl
@[simp] theorem rn_fresh (ρ : T₁.FunSym → T₂.FunSym) (n : Nat) :
    rn ρ (.fresh n : GTerm T₁ V) = .fresh n := rfl
@[simp] theorem rn_const (ρ : T₁.FunSym → T₂.FunSym) (s : String) :
    rn ρ (.const s : GTerm T₁ V) = .const s := rfl
@[simp] theorem rn_func (ρ : T₁.FunSym → T₂.FunSym) (f : T₁.FunSym) (args : List (GTerm T₁ V)) :
    rn ρ (.func f args) = .func (ρ f) (args.map (rn ρ)) := by
  simp [rn]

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
theorem rn_eval (ρ : T₁.FunSym → T₂.FunSym) (σ : V → GTerm T₁ W) (p : GTerm T₁ V) :
    rn ρ (p.eval σ) = (rn ρ p).eval (fun x => rn ρ (σ x)) := by
  induction p using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [eval_func', rn_func, rn_func, eval_func']
    simp only [List.map_map, Function.comp_def, GTerm.func.injEq, true_and]
    exact List.map_congr_left ih

/-- Renaming twice is renaming by the composite. -/
theorem rn_rn {T₃ : GTermSignature} (ρ : T₁.FunSym → T₂.FunSym) (ρ' : T₂.FunSym → T₃.FunSym)
    (t : GTerm T₁ V) : rn ρ' (rn ρ t) = rn (fun f => ρ' (ρ f)) t := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [rn_func, List.map_map, Function.comp_def, GTerm.func.injEq, true_and]
    exact List.map_congr_left ih

theorem rn_id (t : GTerm T₁ V) : rn (fun f => f) t = t := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [rn_func, GTerm.func.injEq, true_and]
    exact (List.map_congr_left ih).trans (List.map_id' _)

theorem rn_leftInv {ρ : T₁.FunSym → T₂.FunSym} {ρ' : T₂.FunSym → T₁.FunSym}
    (h : ∀ f, ρ' (ρ f) = f) (t : GTerm T₁ V) : rn ρ' (rn ρ t) = t := by
  rw [rn_rn]; simp only [h]; exact rn_id t

theorem metas_rn (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁ V) : (rn ρ t).metas = t.metas := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [rn_func, GTermPattern.metas_func, List.flatMap_map]
    exact List.flatMap_congr ih

theorem wellFormed_rn (ρ : T₁.FunSym → T₂.FunSym)
    (har : ∀ f, T₂.funArity (ρ f) = T₁.funArity f) (t : GTerm T₁ V) :
    (rn ρ t).wellFormed = t.wellFormed := by
  induction t using termInd with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [rn_func, GTermPattern.wellFormed_func, List.length_map, har, List.all_map,
      Function.comp_def]
    congr 1
    exact allCongr ih

theorem isFresh_rn (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁) : (rn ρ t).IsFresh ↔ t.IsFresh := by
  cases t <;> exact Iff.rfl

theorem isConst_rn (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁) : (rn ρ t).IsConst ↔ t.IsConst := by
  cases t <;> exact Iff.rfl

end Terms

/-! ## Facts, actions, side conditions -/

section Facts
variable (m : SigMap Sig₁ Sig₂)

/-- A fact with its symbols renamed. -/
def rnFact : GFact Sig₁ V → GFact Sig₂ V
  | .In t => .In (rn m.fn t)
  | .Out t => .Out (rn m.fn t)
  | .Fr t => .Fr (rn m.fn t)
  | .KD t => .KD (rn m.fn t)
  | .KU t => .KU (rn m.fn t)
  | .K t => .K (rn m.fn t)
  | .ProtoFact s args => .ProtoFact (m.fact s) (args.map (rn m.fn))

/-- An action with its symbols renamed. -/
def rnAct : GAction Sig₁ V → GAction Sig₂ V
  | .Fresh t => .Fresh (rn m.fn t)
  | .K t => .K (rn m.fn t)
  | .KU t => .KU (rn m.fn t)
  | .ProtoAction a args => .ProtoAction (m.act a) (args.map (rn m.fn))

/-- A side condition with its symbols renamed. -/
def rnCond : GTermCondition Sig₁.toGTermSignature → GTermCondition Sig₂.toGTermSignature
  | .isFresh t => .isFresh (rn m.fn t)
  | .isConst t => .isConst (rn m.fn t)

theorem rnFact_eval (σ : V → GTerm Sig₁.toGTermSignature W) (F : GFact Sig₁ V) :
    rnFact m (F.eval σ) = (rnFact m F).eval (fun x => rn m.fn (σ x)) := by
  cases F <;> simp [rnFact, GFact.eval, rn_eval, List.map_map, Function.comp_def]

theorem rnAct_eval (σ : V → GTerm Sig₁.toGTermSignature W) (A : GAction Sig₁ V) :
    rnAct m (A.eval σ) = (rnAct m A).eval (fun x => rn m.fn (σ x)) := by
  cases A <;> simp [rnAct, GAction.eval, rn_eval, List.map_map, Function.comp_def]

theorem isPersistent_rnFact (F : GFact Sig₁ V) : (rnFact m F).isPersistent = F.isPersistent := by
  cases F <;> simp [rnFact, GFact.isPersistent, m.fact_persistent]

theorem metas_rnFact (F : GFact Sig₁ V) : (rnFact m F).metas = F.metas := by
  cases F <;> simp [rnFact, GFact.metas, metas_rn, List.flatMap_map]

theorem metas_rnAct (A : GAction Sig₁ V) : (rnAct m A).metas = A.metas := by
  cases A <;> simp [rnAct, GAction.metas, metas_rn, List.flatMap_map]

theorem wellFormed_rnFact (F : GFact Sig₁ V) : (rnFact m F).wellFormed = F.wellFormed := by
  cases F <;> simp [rnFact, GFact.wellFormed, wellFormed_rn _ m.fn_arity, m.fact_arity,
    List.all_map, Function.comp_def]

theorem wellFormed_rnAct (A : GAction Sig₁ V) : (rnAct m A).wellFormed = A.wellFormed := by
  cases A <;> simp [rnAct, GAction.wellFormed, wellFormed_rn _ m.fn_arity, m.act_arity,
    List.all_map, Function.comp_def]

theorem rnFact_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (F : GFact Sig₁ V) :
    rnFact m' (rnFact m F) = F := by
  cases F <;> simp [rnFact, rn_leftInv h.fn, h.fact, List.map_map, Function.comp_def]

theorem rnAct_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (A : GAction Sig₁ V) :
    rnAct m' (rnAct m A) = A := by
  cases A <;> simp [rnAct, rn_leftInv h.fn, h.act, List.map_map, Function.comp_def]

theorem rnCond_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (c : GTermCondition Sig₁.toGTermSignature) : rnCond m' (rnCond m c) = c := by
  cases c <;> simp [rnCond, rn_leftInv h.fn]

end Facts

/-! ## Rules -/

section Rules
variable (m : SigMap Sig₁ Sig₂)

/-- A rule with its symbols renamed: same name, parameters and shape. -/
def rnRule (r : GProtocolRule Sig₁) : GProtocolRule Sig₂ where
  name := r.name
  params := r.params
  premises := r.premises.map (rnFact m)
  actions := r.actions.map (rnAct m)
  conclusions := r.conclusions.map (rnFact m)
  sideConditions := r.sideConditions.map (rnCond m)

/-- **Renaming keeps a rule's validity**, for each role. -/
theorem valid_rnRule (r : GProtocolRule Sig₁) (role : RuleRole) :
    (rnRule m r).valid role = r.valid role := by
  have hmetas : (rnRule m r).metas = r.metas := by
    simp only [GProtocolRule.metas, rnRule, List.flatMap_map]
    congr 1; congr 1; congr 1
    · exact List.flatMap_congr fun F _ => metas_rnFact m F
    · exact List.flatMap_congr fun A _ => metas_rnAct m A
    · exact List.flatMap_congr fun F _ => metas_rnFact m F
    · exact List.flatMap_congr fun c _ => by cases c <;> simp [rnCond, GTermCondition.metas, metas_rn]
  have hscoped : (rnRule m r).wellScoped = r.wellScoped := by
    simp only [GProtocolRule.wellScoped, hmetas]; rfl
  have hformed : (rnRule m r).wellFormed = r.wellFormed := by
    simp only [GProtocolRule.wellFormed, rnRule, List.all_map, Function.comp_def,
      wellFormed_rnFact, wellFormed_rnAct]
    congr 1
    apply allCongr
    intro c _
    cases c <;> simp [rnCond, GTermCondition.wellFormed, wellFormed_rn _ m.fn_arity]
  have hprem : (rnRule m r).premisesProtocolOnly = r.premisesProtocolOnly := by
    simp only [GProtocolRule.premisesProtocolOnly, rnRule, List.all_map, Function.comp_def]
    apply allCongr; intro F _; cases F <;> rfl
  have hconc : (rnRule m r).conclusionsProtocolOnly = r.conclusionsProtocolOnly := by
    simp only [GProtocolRule.conclusionsProtocolOnly, rnRule, List.all_map, Function.comp_def]
    apply allCongr; intro F _; cases F <;> rfl
  have hact : (rnRule m r).actionsProtocolOnly = r.actionsProtocolOnly := by
    simp only [GProtocolRule.actionsProtocolOnly, rnRule, List.all_map, Function.comp_def]
    apply allCongr; intro A _; cases A <;> rfl
  have hside : (rnRule m r).sidesOnVariables = r.sidesOnVariables := by
    simp only [GProtocolRule.sidesOnVariables, rnRule, List.all_map, Function.comp_def]
    apply allCongr; intro c _
    rcases c with t | t <;> cases t <;> rfl
  simp only [GProtocolRule.valid, hscoped, hformed, hprem, hconc, hact, hside]

/-- A lawful rule with its symbols renamed. -/
def rnLawful (r : GLawfulProtocolRule Sig₁) : GLawfulProtocolRule Sig₂ where
  rule := rnRule m r.rule
  role := r.role
  valid := by rw [valid_rnRule]; exact r.valid

theorem rnLawful_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (r : GLawfulProtocolRule Sig₁) :
    rnLawful m' (rnLawful m r) = r := by
  rcases r with ⟨⟨name, params, prem, acts, concl, sides⟩, role, valid⟩
  simp only [rnLawful, rnRule, List.map_map, Function.comp_def, rnFact_leftInv m h,
    rnAct_leftInv m h, rnCond_leftInv m h, List.map_id']

end Rules

/-! ## Equations, formulas, theories, models -/

section Model
variable (m : SigMap Sig₁ Sig₂)

/-- An equation with its symbols renamed. -/
def rnEq (e : GTermPattern Sig₁.toGTermSignature × GTermPattern Sig₁.toGTermSignature) :
    GTermPattern Sig₂.toGTermSignature × GTermPattern Sig₂.toGTermSignature :=
  (rn m.fn e.1, rn m.fn e.2)

theorem rnEq_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (e : GTermPattern Sig₁.toGTermSignature × GTermPattern Sig₁.toGTermSignature) :
    rnEq m' (rnEq m e) = e := by
  simp [rnEq, rn_leftInv h.fn]

/-- A formula with its symbols renamed. -/
def rnFormula : TraceFormula Sig₁ → TraceFormula Sig₂
  | .tt => .tt
  | .ff => .ff
  | .action F i => .action (rnAct m F) i
  | .tLt i j => .tLt i j
  | .tEq i j => .tEq i j
  | .mEq a b => .mEq (rn m.fn a) (rn m.fn b)
  | .neg ψ => .neg (rnFormula ψ)
  | .and a b => .and (rnFormula a) (rnFormula b)
  | .or a b => .or (rnFormula a) (rnFormula b)
  | .imp a b => .imp (rnFormula a) (rnFormula b)
  | .allM s x ψ => .allM s x (rnFormula ψ)
  | .exM s x ψ => .exM s x (rnFormula ψ)
  | .allT i ψ => .allT i (rnFormula ψ)
  | .exT i ψ => .exT i (rnFormula ψ)

theorem rnFormula_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (φ : TraceFormula Sig₁) :
    rnFormula m' (rnFormula m φ) = φ := by
  induction φ <;> simp_all [rnFormula, rnAct_leftInv m h, rn_leftInv h.fn]

/-- A theory with its symbols renamed. -/
def rnTheory (T : Theory Sig₁) : Theory Sig₂ where
  symbols := T.symbols.map m.fn
  equations := T.equations.map (rnEq m)
  attackerRules := T.attackerRules.map (rnLawful m)

/-- **A model with its symbols renamed.** -/
def rnModel (M : Model Sig₁) : Model Sig₂ where
  theories := M.theories.map (rnTheory m)
  attacker := M.attacker.map (rnLawful m)
  protocolRules := M.protocolRules.map (rnLawful m)
  restrictions := M.restrictions.map (rnFormula m)
  protocol := by
    have := M.protocol
    simp only [List.all_map, Function.comp_def, rnLawful] at this ⊢
    exact this

theorem rnModel_equations (M : Model Sig₁) :
    (rnModel m M).equations = M.equations.map (rnEq m) := by
  simp [rnModel, Model.equations, rnTheory, List.map_flatMap, List.flatMap_map]

theorem rnModel_rules (M : Model Sig₁) :
    (rnModel m M).rules = M.rules.map (rnLawful m) := by
  simp [rnModel, Model.rules]

end Model

end Tamalean.Test.Probe.Rename
