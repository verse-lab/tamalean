import Tamalean.Core.Search.Invariant.Pieces

/-!
# No context the checker reaches stores a fact in a state

A context's expansion reads a fact in the state at a node's slot as a premise of the node
(`Node.recordPremise`).  Nothing else puts a fact in a state (`Constraint.factInState`) into a
context: no reduction of the scope adds one, and a seed and a source table's goal have formulas
and sort conditions only.  So no context the checker reaches from a seed without one stores one
(`Invariant.noFactInState`), and every fact in a state its expansion reads is a premise of one of
its nodes.

The invariant is one of the framework's (`noFactInStateInv`, in the category of the loose records
of a step).  Three pieces write that category, and none of them a fact in a state: a recorded
step records its node's conclusions (`stepRecord`), a copy restates a premise or a fresh name taken
(`copyWith`, `copyAssigned`), and a case of the source table renames a leaf that stores none.  The
frame rule keeps every other piece.  The two rewrites keep a fact in a state one and make no other
constraint one.
-/

namespace Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The constraint is a fact in a state (`factInState`). -/
def Constraint.isFactInState : Constraint Sig → Bool
  | .factInState _ _ => true
  | _ => false

/-- Substituting a definition keeps a fact in a state one, and makes no other constraint one. -/
@[simp] theorem Constraint.isFactInState_substitute (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substitute T x t).isFactInState = c.isFactInState := by
  cases c with
  | irreducible p => simp only [Constraint.substitute]; split <;> rfl
  | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
  | _ => rfl

/-- Rewriting a term keeps a fact in a state one, and makes no other constraint one. -/
@[simp] theorem Constraint.isFactInState_replaceP (p q : Sig.GTermPattern) (c : Constraint Sig) :
    (c.replaceP p q).isFactInState = c.isFactInState := by
  cases c with
  | termCondition c => cases c <;> rfl
  | _ => rfl

/-- Renaming keeps a fact in a state one, and makes no other constraint one. -/
@[simp] theorem Constraint.isFactInState_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (c : Constraint Sig) :
    (c.rename σ ρ).isFactInState = c.isFactInState := by
  cases c <;> rfl

/-- A copy is no fact in a state: it restates a premise or a fresh name taken (`copyWith`,
`copyAssigned`). -/
theorem Constraint.isFactInState_of_copy {c₀ c : Constraint Sig}
    (h : (∃ a b, copyWith a b c₀ = some c) ∨ ∃ A, copyAssigned A c₀ = some c) :
    c.isFactInState = false := by
  rcases h with ⟨a, b, h⟩ | ⟨A, h⟩
  · unfold copyWith at h
    split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h
  · unfold copyAssigned at h
    split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- A constraint outside the loose records of a step is no fact in a state. -/
theorem isFactInState_of_cat {c : Constraint Sig} (h : c.cat ≠ .loose) :
    c.isFactInState = false := by
  cases c <;> first | rfl | exact absurd rfl h

/-! ## Contexts that store no fact in a state -/

/-- **No fact in a state** (`Constraint.factInState`): every fact in a state the context's
expansion reads is a premise of one of its nodes (`Node.recordPremise`). -/
def NoFactInState (ctx : Ctx Sig) : Prop := ∀ F s, Constraint.factInState F s ∉ ctx

/-- A context without constraints but formulas and sort conditions (`Ctx.formulasAndSortsB`)
stores no fact in a state. -/
theorem noFactInState_of_formulasAndSortsB {ctx : Ctx Sig} (h : ctx.formulasAndSortsB = true) :
    NoFactInState ctx := fun _ _ hp => by
  simpa [Constraint.isFormulaOrSort] using List.all_eq_true.mp h _ hp

/-- **The invariant**: a constraint is good where it is no fact in a state.  It constrains the
loose records of a step. -/
def noFactInStateInv : LocalInv Sig where
  Good _ c := c.isFactInState = false
  mono h _ := h
  cats k := k == .loose
  off {_ c} h := by cases c <;> first | rfl | simp [Constraint.cat] at h

theorem holds_noFactInStateInv {ctx : Ctx Sig} :
    (noFactInStateInv (Sig := Sig)).Holds ctx ↔ NoFactInState ctx := by
  refine ⟨fun h F s hc => (nomatch h _ hc), fun h c hc => ?_⟩
  cases c with
  | factInState F s => exact absurd hc (h F s)
  | _ => rfl

/-- **Every piece keeps the invariant**: a recorded step adds its node's conclusions, its
premises exploited and equations; a copy restates a premise or a fresh name taken; a case of the
table renames a leaf that stores no fact in a state.  No other piece writes a loose record. -/
theorem noFactInState_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : noFactInStateInv.OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table noFactInStateInv := by
  intro p
  cases p
  case recorded lr u off d base =>
    intro _ _ _ _ _ _ _ c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases cat_withExploit registry hc with hc | h | h | h | h | h
      · simp only [stepRecord, List.mem_cons, List.mem_map] at hc
        rcases hc with rfl | ⟨_, -, rfl⟩ <;> rfl
      all_goals exact isFactInState_of_cat (by simp [h])
    · exact isFactInState_of_cat (by simp [cat_unifiedEquations hc])
  case copy c₀ c =>
    intro _ _ _ hf _ _ _ d hd
    simp only [Piece.denote, List.mem_singleton] at hd
    subst hd
    exact Constraint.isFactInState_of_copy hf.2
  case imported e n u leaf =>
    intro _ _ _ hf _ _ _ c hc
    obtain ⟨-, he, hleaf, -⟩ := hf
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    exact (Constraint.isFactInState_rename _ _ d).trans ((ht e he).2 leaf hleaf d hd)
  all_goals exact Piece.keeps_of_framed registry table rfl

/-- **Both rewrites keep the invariant**: they keep a fact in a state one, and make no other
constraint one. -/
theorem noFactInState_rewrites (registry : GRuleRegistry Sig) :
    (noFactInStateInv (Sig := Sig)).Rewrites registry where
  substitute hf h := by
    refine noFactInStateInv.holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact (Constraint.isFactInState_substitute _ _ _ c₀).trans (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        rfl
  normalize _ h c hc := by
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (Constraint.isFactInState_replaceP _ _ c₀).trans (h c₀ hc₀)

end Tamalean.Core.Refutation.Search
