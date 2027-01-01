module

public import Tamalean.Spec.Model.Rename
public import Tamalean.Spec.Model.Proofs.Pattern

/-!
# Renaming a signature's symbols: the proofs

Renaming keeps a term's variables and well-formedness, and so a rule's validity for each role
(`GProtocolRule.valid_rename`), which `GLawfulProtocolRule.rename` uses.  Proofs only: a reader of
the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Spec

private theorem allCongr {α : Type _} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

private theorem flatMapCongr {α β : Type _} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

namespace GTerm

variable {T₁ T₂ : GTermSignature} {V : Type}

@[simp] theorem renameList_eq (ρ : T₁.FunSym → T₂.FunSym) (ps : List (GTerm T₁ V)) :
    renameList ρ ps = ps.map (rename ρ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [renameList, ih]

@[simp] theorem rename_metaVar (ρ : T₁.FunSym → T₂.FunSym) (x : V) :
    rename ρ (.metaVar x : GTerm T₁ V) = .metaVar x := rfl
@[simp] theorem rename_fresh (ρ : T₁.FunSym → T₂.FunSym) (n : Nat) :
    rename ρ (.fresh n : GTerm T₁ V) = .fresh n := rfl
@[simp] theorem rename_const (ρ : T₁.FunSym → T₂.FunSym) (s : String) :
    rename ρ (.const s : GTerm T₁ V) = .const s := rfl
@[simp] theorem rename_func (ρ : T₁.FunSym → T₂.FunSym) (f : T₁.FunSym)
    (args : List (GTerm T₁ V)) : rename ρ (.func f args) = .func (ρ f) (args.map (rename ρ)) := by
  simp [rename]

mutual
/-- Induction over terms: the `func` case gets every argument's hypothesis. -/
theorem induction {motive : GTerm T₁ V → Prop}
    (metaVar : ∀ x, motive (.metaVar x)) (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ a ∈ args, motive a) → motive (.func f args)) :
    (t : GTerm T₁ V) → motive t
  | .metaVar x => metaVar x
  | .fresh n => fresh n
  | .const s => const s
  | .func f args => func f args (inductionList metaVar fresh const func args)

theorem inductionList {motive : GTerm T₁ V → Prop}
    (metaVar : ∀ x, motive (.metaVar x)) (fresh : ∀ n, motive (.fresh n))
    (const : ∀ s, motive (.const s))
    (func : ∀ f args, (∀ a ∈ args, motive a) → motive (.func f args)) :
    (ts : List (GTerm T₁ V)) → ∀ a ∈ ts, motive a
  | [], _, ha => nomatch ha
  | t :: ts, a, ha =>
    match List.mem_cons.mp ha with
    | Or.inl heq => heq ▸ induction metaVar fresh const func t
    | Or.inr hmem => inductionList metaVar fresh const func ts a hmem
end

theorem metas_rename (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁ V) :
    (rename ρ t).metas = t.metas := by
  induction t using induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [rename_func, GTermPattern.metas_func, List.flatMap_map]
    exact flatMapCongr ih

theorem wellFormed_rename (ρ : T₁.FunSym → T₂.FunSym)
    (har : ∀ f, T₂.funArity (ρ f) = T₁.funArity f) (t : GTerm T₁ V) :
    (rename ρ t).wellFormed = t.wellFormed := by
  induction t using induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [rename_func, GTermPattern.wellFormed_func, List.length_map, har, List.all_map,
      Function.comp_def]
    congr 1
    exact allCongr ih

end GTerm

variable {Sig₁ Sig₂ : GProtocolSignature} {V : Type} (m : SigMap Sig₁ Sig₂)

theorem GFact.metas_rename (F : GFact Sig₁ V) : (F.rename m).metas = F.metas := by
  cases F <;> simp [GFact.rename, GFact.metas, GTerm.metas_rename, List.flatMap_map]

theorem GAction.metas_rename (A : GAction Sig₁ V) : (A.rename m).metas = A.metas := by
  cases A <;> simp [GAction.rename, GAction.metas, GTerm.metas_rename, List.flatMap_map]

theorem GFact.wellFormed_rename (F : GFact Sig₁ V) : (F.rename m).wellFormed = F.wellFormed := by
  cases F <;> simp [GFact.rename, GFact.wellFormed, GTerm.wellFormed_rename _ m.fn_arity,
    m.fact_arity, List.all_map, Function.comp_def]

theorem GAction.wellFormed_rename (A : GAction Sig₁ V) :
    (A.rename m).wellFormed = A.wellFormed := by
  cases A <;> simp [GAction.rename, GAction.wellFormed, GTerm.wellFormed_rename _ m.fn_arity,
    m.act_arity, List.all_map, Function.comp_def]

/-- **Renaming keeps a rule's validity**, for each role. -/
theorem GProtocolRule.valid_rename (r : GProtocolRule Sig₁) (role : RuleRole) :
    (r.rename m).valid role = r.valid role := by
  have hmetas : (r.rename m).metas = r.metas := by
    simp only [GProtocolRule.metas, GProtocolRule.rename, List.flatMap_map]
    congr 1; congr 1; congr 1
    · exact flatMapCongr fun F _ => GFact.metas_rename m F
    · exact flatMapCongr fun A _ => GAction.metas_rename m A
    · exact flatMapCongr fun F _ => GFact.metas_rename m F
    · exact flatMapCongr fun c _ => by
        cases c <;> simp [GTermCondition.rename, GTermCondition.metas, GTerm.metas_rename]
  have hscoped : (r.rename m).wellScoped = r.wellScoped := by
    simp only [GProtocolRule.wellScoped, hmetas]; rfl
  have hformed : (r.rename m).wellFormed = r.wellFormed := by
    simp only [GProtocolRule.wellFormed, GProtocolRule.rename, List.all_map, Function.comp_def,
      GFact.wellFormed_rename, GAction.wellFormed_rename]
    congr 1
    apply allCongr
    intro c _
    cases c <;> simp [GTermCondition.rename, GTermCondition.wellFormed,
      GTerm.wellFormed_rename _ m.fn_arity]
  have hprem : (r.rename m).premisesProtocolOnly = r.premisesProtocolOnly := by
    simp only [GProtocolRule.premisesProtocolOnly, GProtocolRule.rename, List.all_map,
      Function.comp_def]
    apply allCongr; intro F _; cases F <;> rfl
  have hconc : (r.rename m).conclusionsProtocolOnly = r.conclusionsProtocolOnly := by
    simp only [GProtocolRule.conclusionsProtocolOnly, GProtocolRule.rename, List.all_map,
      Function.comp_def]
    apply allCongr; intro F _; cases F <;> rfl
  have hact : (r.rename m).actionsProtocolOnly = r.actionsProtocolOnly := by
    simp only [GProtocolRule.actionsProtocolOnly, GProtocolRule.rename, List.all_map,
      Function.comp_def]
    apply allCongr; intro A _; cases A <;> rfl
  have hside : (r.rename m).sidesOnVariables = r.sidesOnVariables := by
    simp only [GProtocolRule.sidesOnVariables, GProtocolRule.rename, List.all_map,
      Function.comp_def]
    apply allCongr; intro c _
    rcases c with t | t <;> cases t <;> rfl
  simp only [GProtocolRule.valid, hscoped, hformed, hprem, hconc, hact, hside]

end Tamalean.Spec
