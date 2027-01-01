module

public import Tamalean.Spec.Statements

/-!
# Renaming a signature's symbols: the syntax

The specification renames terms, facts, actions, side conditions, rules and equations along a map
of protocol signatures (`SigMap`, `Tamalean/Spec/Model/Rename.lean`).  This file renames formulas
too, and proves that renaming commutes with instantiation and that a map with a left inverse
(`SigMap.LeftInv`) renames back.
-/

@[expose] public section

open Tamalean.Spec

/-- `m'` undoes `m`. -/
structure Tamalean.Spec.SigMap.LeftInv {Sig₁ Sig₂ : GProtocolSignature} (m' : SigMap Sig₂ Sig₁)
    (m : SigMap Sig₁ Sig₂) : Prop where
  fn : ∀ f, m'.fn (m.fn f) = f
  fact : ∀ s, m'.fact (m.fact s) = s
  act : ∀ a, m'.act (m.act a) = a

namespace Tamalean.Metatheory.SymbolRenaming

variable {Sig₁ Sig₂ : GProtocolSignature} {V W : Type}

/-! ## Terms -/

section Terms
variable {T₁ T₂ : GTermSignature}

theorem eval_func' (f : T₁.FunSym) (args : List (GTerm T₁ V)) (σ : V → GTerm T₁ W) :
    (GTerm.func f args).eval σ = .func f (args.map (·.eval σ)) := by
  rw [show (GTerm.func f args).eval σ = .func f (GTerm.evalList args σ) from rfl,
    GTermPattern.evalList_eq]

/-- Renaming commutes with instantiation. -/
theorem term_eval (ρ : T₁.FunSym → T₂.FunSym) (σ : V → GTerm T₁ W) (p : GTerm T₁ V) :
    (p.eval σ).rename ρ = (p.rename ρ).eval (fun x => (σ x).rename ρ) := by
  induction p using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    rw [eval_func', GTerm.rename_func, GTerm.rename_func, eval_func']
    simp only [List.map_map, Function.comp_def, GTerm.func.injEq, true_and]
    exact List.map_congr_left ih

/-- Renaming twice is renaming by the composite. -/
theorem term_term {T₃ : GTermSignature} (ρ : T₁.FunSym → T₂.FunSym) (ρ' : T₂.FunSym → T₃.FunSym)
    (t : GTerm T₁ V) : (t.rename ρ).rename ρ' = t.rename (fun f => ρ' (ρ f)) := by
  induction t using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [GTerm.rename_func, List.map_map, Function.comp_def, GTerm.func.injEq, true_and]
    exact List.map_congr_left ih

theorem term_id (t : GTerm T₁ V) : t.rename (fun f => f) = t := by
  induction t using GTerm.induction with
  | metaVar x => rfl
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
    simp only [GTerm.rename_func, GTerm.func.injEq, true_and]
    exact (List.map_congr_left ih).trans (List.map_id' _)

theorem term_leftInv {ρ : T₁.FunSym → T₂.FunSym} {ρ' : T₂.FunSym → T₁.FunSym}
    (h : ∀ f, ρ' (ρ f) = f) (t : GTerm T₁ V) : (t.rename ρ).rename ρ' = t := by
  rw [term_term]; simp only [h]; exact term_id t

theorem isFresh_term (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁) :
    (t.rename ρ).IsFresh ↔ t.IsFresh := by
  cases t <;> exact Iff.rfl

theorem isConst_term (ρ : T₁.FunSym → T₂.FunSym) (t : GTerm T₁) :
    (t.rename ρ).IsConst ↔ t.IsConst := by
  cases t <;> exact Iff.rfl

end Terms

/-! ## Facts, actions, side conditions, rules, equations -/

section Facts
variable (m : SigMap Sig₁ Sig₂)

theorem fact_eval (σ : V → GTerm Sig₁.toGTermSignature W) (F : GFact Sig₁ V) :
    (F.eval σ).rename m = (F.rename m).eval (fun x => (σ x).rename m.fn) := by
  cases F <;> simp [GFact.rename, GFact.eval, term_eval, List.map_map, Function.comp_def]

theorem action_eval (σ : V → GTerm Sig₁.toGTermSignature W) (A : GAction Sig₁ V) :
    (A.eval σ).rename m = (A.rename m).eval (fun x => (σ x).rename m.fn) := by
  cases A <;> simp [GAction.rename, GAction.eval, term_eval, List.map_map, Function.comp_def]

theorem isPersistent_fact (F : GFact Sig₁ V) : (F.rename m).isPersistent = F.isPersistent := by
  cases F <;> simp [GFact.rename, GFact.isPersistent, m.fact_persistent]

theorem fact_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (F : GFact Sig₁ V) :
    (F.rename m).rename m' = F := by
  cases F <;> simp [GFact.rename, term_leftInv h.fn, h.fact, List.map_map, Function.comp_def]

theorem action_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m) (A : GAction Sig₁ V) :
    (A.rename m).rename m' = A := by
  cases A <;> simp [GAction.rename, term_leftInv h.fn, h.act, List.map_map, Function.comp_def]

theorem sideCond_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (c : GTermCondition Sig₁.toGTermSignature) : (c.rename m).rename m' = c := by
  cases c <;> simp [GTermCondition.rename, term_leftInv h.fn]

theorem lawfulRule_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (r : GLawfulProtocolRule Sig₁) : (r.rename m).rename m' = r := by
  rcases r with ⟨⟨name, params, prem, acts, concl, sides⟩, role, valid⟩
  simp only [GLawfulProtocolRule.rename, GProtocolRule.rename, List.map_map, Function.comp_def,
    fact_leftInv m h, action_leftInv m h, sideCond_leftInv m h, List.map_id']

theorem equations_leftInv {m' : SigMap Sig₂ Sig₁} (h : m'.LeftInv m)
    (E : Equations Sig₁.toGTermSignature) : (E.rename m.fn).rename m'.fn = E := by
  simp [Equations.rename, List.map_map, Function.comp_def, term_leftInv h.fn]

end Facts

/-! ## Formulas -/

section Formulas
variable (m : SigMap Sig₁ Sig₂)

/-- A formula with its symbols renamed. -/
def formula : TraceFormula Sig₁ → TraceFormula Sig₂
  | .tt => .tt
  | .ff => .ff
  | .action F i => .action (F.rename m) i
  | .tLt i j => .tLt i j
  | .tEq i j => .tEq i j
  | .mEq a b => .mEq (a.rename m.fn) (b.rename m.fn)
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

end Formulas

end Tamalean.Metatheory.SymbolRenaming
