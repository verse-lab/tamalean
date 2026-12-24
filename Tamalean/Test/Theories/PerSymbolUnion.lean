module

public import Tamalean.Metatheory.Theories.PerSymbol
public import Tamalean.Metatheory.Theory.JoinLaws

/-!
# Two theories described per symbol, combined

Two tables with no symbol in common unite into one table (`union`), whose normalizer is the join
of the two theories (`top_union`).  The join's equations are the two theories', up to order
(`join_equations`), and it has the laws the frontend reads, from each theory's facts per symbol,
with no proof of its own (`join_laws`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.PerSymbolUnion

open Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories.PerSymbol

variable {TSig : GTermSignature}

/-- The union of two tables with no symbol in common. -/
def union (P₁ P₂ : PerSymbol TSig) (h : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup) :
    PerSymbol TSig := ⟨P₁.entries ++ P₂.entries, h⟩

variable {P₁ P₂ : PerSymbol TSig} {E₁ E₂ rules₁ rules₂ : Equations TSig}
  (h₁ : Laws P₁ E₁ rules₁) (h₂ : Laws P₂ E₂ rules₂)
  (hn : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup)

theorem mem_of_not_isOpaque {P : PerSymbol TSig} {f : TSig.FunSym} (hf : P.isOpaque f = false) :
    ∃ k, (f, k) ∈ P.entries := by
  cases hl : P.lookup f with
  | none => simp [isOpaque_iff.mpr hl] at hf
  | some k => exact ⟨k, mem_of_lookup hl⟩

include hn in
theorem disjoint : (rtheory P₁ E₁ rules₁ h₁).Disjoint (rtheory P₂ E₂ rules₂ h₂) := by
  intro f
  show P₁.isOpaque f = true ∨ P₂.isOpaque f = true
  cases hf₁ : P₁.isOpaque f
  · cases hf₂ : P₂.isOpaque f
    · obtain ⟨k₁, hk₁⟩ := mem_of_not_isOpaque hf₁
      obtain ⟨k₂, hk₂⟩ := mem_of_not_isOpaque hf₂
      rw [List.map_append, List.nodup_append] at hn
      exact absurd rfl (hn.2.2 f (List.mem_map_of_mem (f := (·.1)) hk₁) f
        (List.mem_map_of_mem (f := (·.1)) hk₂))
    · exact .inr rfl
  · exact .inl rfl

/-- A table's symbols are normalized alike in the union, without merges. -/
theorem baseTop_union_left {f : TSig.FunSym} {k : SymbolNorm TSig} (hk : (f, k) ∈ P₁.entries) :
    (union P₁ P₂ hn).baseTop f = P₁.baseTop f := by
  funext args
  rw [baseTop_of_lookup (lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ hk)),
    baseTop_of_lookup (lookup_of_mem hk)]

theorem baseTop_union_right {f : TSig.FunSym} {k : SymbolNorm TSig} (hk : (f, k) ∈ P₂.entries) :
    (union P₁ P₂ hn).baseTop f = P₂.baseTop f := by
  funext args
  rw [baseTop_of_lookup (lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_right _ hk)),
    baseTop_of_lookup (lookup_of_mem hk)]

/-- **The union's normalizer is the join's**, for tables of primitives none hand-written, whose
merges normalize by their own table's symbols. -/
theorem top_union (hr₁ : ∀ e ∈ P₁.entries, Recognized P₁ e.1 e.2)
    (hr₂ : ∀ e ∈ P₂.entries, Recognized P₂ e.1 e.2)
    (hw₁ : ∀ e ∈ P₁.entries, e.2.handWritten = false)
    (hw₂ : ∀ e ∈ P₂.entries, e.2.handWritten = false) :
    (union P₁ P₂ hn).top = joinTop (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂) := by
  funext f args
  show _ = if P₁.isOpaque f = false then P₁.top f args
    else if P₂.isOpaque f = false then P₂.top f args else .func f args
  cases hl₁ : P₁.lookup f with
  | some k =>
      have hm : (f, k) ∈ (union P₁ P₂ hn).entries := List.mem_append_left _ (mem_of_lookup hl₁)
      rw [top_of_lookup (lookup_of_mem hm), ite_eq_left (isOpaque_of_mem (mem_of_lookup hl₁)),
        top_of_lookup hl₁, apply_base_congr hr₁ hw₁ (mem_of_lookup hl₁)
          fun g _ hg => ⟨baseTop_union_left hn hg,
            lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ hg), lookup_of_mem hg⟩]
  | none =>
      rw [ite_eq_right (by simp [isOpaque_iff.mpr hl₁])]
      cases hl₂ : P₂.lookup f with
      | some k =>
          have hm : (f, k) ∈ (union P₁ P₂ hn).entries :=
            List.mem_append_right _ (mem_of_lookup hl₂)
          rw [top_of_lookup (lookup_of_mem hm), ite_eq_left (isOpaque_of_mem (mem_of_lookup hl₂)),
            top_of_lookup hl₂, apply_base_congr hr₂ hw₂ (mem_of_lookup hl₂)
              fun g _ hg => ⟨baseTop_union_right hn hg,
                lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_right _ hg),
                lookup_of_mem hg⟩]
      | none =>
          rw [ite_eq_right (by simp [isOpaque_iff.mpr hl₂])]
          cases hl : (union P₁ P₂ hn).lookup f with
          | none => exact top_of_isOpaque (isOpaque_iff.mpr hl) args
          | some k =>
              rcases List.mem_append.mp (mem_of_lookup hl) with hm | hm
              · cases (lookup_of_mem hm).symm.trans hl₁
              · cases (lookup_of_mem hm).symm.trans hl₂

/-- **The join's equations** are, up to order, the two theories'. -/
theorem join_equations (e) :
    e ∈ (RTheory.join (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂)
      (disjoint h₁ h₂ hn) (composable h₁) (composable h₂)).equations ↔ e ∈ E₁ ++ E₂ := by
  rw [List.mem_append, ← rtheory_equations h₁ e, ← rtheory_equations h₂ e]
  simp only [RTheory.equations, RTheory.join, acJoin, AC.ACSpec.equations, List.flatMap_append,
    List.mem_append]
  tauto

/-- **The join's laws**, from each theory's facts per symbol: composable, the swap law and the
layer-atom law. -/
theorem join_laws :
    let R := RTheory.join (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂)
      (disjoint h₁ h₂ hn) (composable h₁) (composable h₂)
    R.Composable ∧ R.SwapAtEach ∧ LayerAtomsClosed (fun f => !R.isOpaque f) R.top :=
  ⟨Join.join_composable _ _ _, (Join.join_composable _ _ _).swapAtEach,
    Join.layerAtomsClosed (disjoint h₁ h₂ hn) (layerAtomsClosed h₁) (layerAtomsClosed h₂)⟩

end Tamalean.Test.Theories.PerSymbolUnion
