module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Parts
public import Tamalean.Metatheory.Theory.JoinLaws

/-!
# Theories whose normalizers are tables, united

Two tables with no symbol in common unite into one table (`union`).  For tables of primitives, its
normalizer is the join of the two theories (`top_union`).  The join's equations are the two
theories', up to order (`join_equations`), and it has the laws the frontend reads, from each
theory's laws, with no proof of its own (`join_laws`).  A table the kernel finds made
of primitives, for equations that are, in any order, AC at its AC symbols and the equations its
entries stand for (`tableOkB`), has its laws for them (`laws_of_check`).  So two theories whose
normalizers are tables (`SymbolNormalizerTheory`) are one such theory
(`SymbolNormalizerTheory.Union`): its equations are the two theories', its table is the union of
theirs, and its laws are the kernel's check of the union, with nothing proved per pair of theories.
A model over several theories names each as a builtin of its own, and the union is its normalizer's
theory: its equations are the builtins' (`mem_equations_cons`).  The frontend gives each theory of
the union the slice of the check it passes.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine

variable {TSig : GTermSignature}

/-- **The union of two tables** with no symbol in common. -/
def union (P₁ P₂ : SymbolNormalizer TSig) (h : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup) :
    SymbolNormalizer TSig :=
  ⟨P₁.entries ++ P₂.entries, h⟩

section Join

open Tamalean.Metatheory.Normalization

variable {P₁ P₂ : SymbolNormalizer TSig} {E₁ E₂ rules₁ rules₂ : Equations TSig}
  (h₁ : LawfulSymbolNormalizer P₁ E₁ rules₁) (h₂ : LawfulSymbolNormalizer P₂ E₂ rules₂)
  (hn : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup)

theorem mem_of_not_isOpaque {P : SymbolNormalizer TSig} {f : TSig.FunSym}
    (hf : P.isOpaque f = false) :
    ∃ k, (f, k) ∈ P.entries := by
  cases hl : P.lookup f with
  | none => simp [isOpaque_iff.mpr hl] at hf
  | some k => exact ⟨k, mem_of_lookup hl⟩

include hn in
theorem rtheory_disjoint : (rtheory P₁ E₁ rules₁ h₁).Disjoint (rtheory P₂ E₂ rules₂ h₂) := by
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

/-- **The union's normalizer is the join's**, for tables of primitives, whose merges normalize by
their own table's symbols. -/
theorem top_union (hr₁ : ∀ e ∈ P₁.entries, Recognized P₁ e.1 e.2)
    (hr₂ : ∀ e ∈ P₂.entries, Recognized P₂ e.1 e.2) :
    (union P₁ P₂ hn).top = joinTop (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂) := by
  funext f args
  show _ = if P₁.isOpaque f = false then P₁.top f args
    else if P₂.isOpaque f = false then P₂.top f args else .func f args
  cases hl₁ : P₁.lookup f with
  | some k =>
      have hm : (f, k) ∈ (union P₁ P₂ hn).entries := List.mem_append_left _ (mem_of_lookup hl₁)
      rw [top_of_lookup (lookup_of_mem hm), ite_eq_left (isOpaque_of_mem (mem_of_lookup hl₁)),
        top_of_lookup hl₁, apply_base_congr hr₁ (mem_of_lookup hl₁)
          fun g _ hg => ⟨baseTop_union_left hn hg,
            lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ hg), lookup_of_mem hg⟩]
  | none =>
      rw [ite_eq_right (by simp [isOpaque_iff.mpr hl₁])]
      cases hl₂ : P₂.lookup f with
      | some k =>
          have hm : (f, k) ∈ (union P₁ P₂ hn).entries :=
            List.mem_append_right _ (mem_of_lookup hl₂)
          rw [top_of_lookup (lookup_of_mem hm), ite_eq_left (isOpaque_of_mem (mem_of_lookup hl₂)),
            top_of_lookup hl₂, apply_base_congr hr₂ (mem_of_lookup hl₂)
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
      (rtheory_disjoint h₁ h₂ hn) (composable h₁) (composable h₂)).equations ↔ e ∈ E₁ ++ E₂ := by
  rw [List.mem_append, ← rtheory_equations h₁ e, ← rtheory_equations h₂ e]
  simp only [RTheory.equations, RTheory.join, acJoin, AC.ACSpec.equations, List.flatMap_append,
    List.mem_append]
  tauto

/-- **The join's laws**, from each theory's facts per symbol: composable, the swap law and the
layer-atom law. -/
theorem join_laws :
    let R := RTheory.join (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂)
      (rtheory_disjoint h₁ h₂ hn) (composable h₁) (composable h₂)
    R.Composable ∧ R.SwapAtEach ∧ LayerAtomsClosed (fun f => !R.isOpaque f) R.top :=
  ⟨Join.join_composable _ _ _, (Join.join_composable _ _ _).swapAtEach,
    Join.layerAtomsClosed (rtheory_disjoint h₁ h₂ hn) (layerAtomsClosed h₁) (layerAtomsClosed h₂)⟩

end Join

/-- **The kernel's check of a table for the equations `E`**: each entry is a primitive of the
table, and `E` has the members of AC at its AC symbols and of the equations its entries stand
for. -/
def tableOkB (P : SymbolNormalizer TSig) (E : Equations TSig) : Bool :=
  P.entries.all (fun e => recognizedB P e.1 e.2) &&
    E.all (· ∈ P.acSpec.equations ++ P.equations) &&
    (P.acSpec.equations ++ P.equations).all (· ∈ E)

/-- **A table the kernel checks has its laws** for the equations it is checked for. -/
theorem laws_of_check {P : SymbolNormalizer TSig} {E : Equations TSig} (h : tableOkB P E = true) :
    LawfulSymbolNormalizer P E := by
  simp only [tableOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, h₁⟩, h₂⟩ := h
  exact LawfulSymbolNormalizer.ofShapes [] (fun e => ⟨h₁ e, h₂ e⟩)
    (fun _ he => equations_sub_tableAgreeing he)
    (fun e he _ hr => .inl (List.mem_flatMap.mpr ⟨e, he, hr⟩)) holds_nil
    fun e he => recognized_of_check (hr e he)

end Tamalean.Metatheory.Theories.SymbolNormalizer

namespace Tamalean.Metatheory.Theories.SymbolNormalizerTheory
open Tamalean.Engine Tamalean.Metatheory.Theories.SymbolNormalizer

variable (S₁ S₂ : GTermSignature → Type) [NormalizedEquationalTheory S₁] [SymbolNormalizerTheory S₁]
  [NormalizedEquationalTheory S₂] [SymbolNormalizerTheory S₂]

/-- **Two theories whose normalizers are tables, side by side**: their symbols, the tables'
symbols distinct, and the union of the tables checked for the two theories' equations.  The
engine's: a model's statements read its theories, one builtin each. -/
structure Union (TSig : GTermSignature) where
  /-- the first theory's symbols -/
  left : S₁ TSig
  /-- the second theory's symbols -/
  right : S₂ TSig
  nodup : (((table left).entries ++ (table right).entries).map (·.1)).Nodup
  ok : tableOkB (union (table left) (table right) nodup)
    (EquationalTheory.equations left ++ EquationalTheory.equations right) = true

namespace Union

variable {S₁ S₂}

/-- The union of the two tables. -/
abbrev unionTable {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : SymbolNormalizer TSig :=
  union (table S.left) (table S.right) S.nodup

/-- **The two theories side by side**: their symbols, equations and attacker rules, one theory's
after the other's. -/
instance theory : EquationalTheory (Union S₁ S₂) where
  symbols S := EquationalTheory.symbols S.left ++ EquationalTheory.symbols S.right
  sharedSymbols S :=
    EquationalTheory.sharedSymbols S.left ++ EquationalTheory.sharedSymbols S.right
  equations S := EquationalTheory.equations S.left ++ EquationalTheory.equations S.right
  attackerRules S :=
    EquationalTheory.attackerRules S.left ++ EquationalTheory.attackerRules S.right
  unionSymbols S := EquationalTheory.unionSymbols S.left ++ EquationalTheory.unionSymbols S.right

/-- **The union's normalizer is the union of the tables**, with the laws the kernel's check
gives. -/
instance normalized : NormalizedEquationalTheory (Union S₁ S₂) :=
  NormalizedEquationalTheory.ofSymbolNormalizer (Symbols := Union S₁ S₂) (P := unionTable)
    fun S => laws_of_check S.ok

instance symbolNormalizerTheory : SymbolNormalizerTheory (Union S₁ S₂) :=
  SymbolNormalizerTheory.ofSymbolNormalizer (Symbols := Union S₁ S₂) (P := unionTable)
    fun S => laws_of_check S.ok

/-- The equations of the builtins `bs`. -/
abbrev builtinEquations {TSig : GTermSignature} (bs : List (Model.Builtin TSig)) :
    Equations TSig :=
  bs.flatMap fun b => b.theory.equations b.S

/-- **A theory's equations are those of the builtin that names it.** -/
theorem mem_equations_one {Symbols : GTermSignature → Type} [EquationalTheory Symbols]
    {TSig : GTermSignature} (S : Symbols TSig) (e) :
    e ∈ EquationalTheory.equations S ↔ e ∈ builtinEquations [(⟨S⟩ : Model.Builtin TSig)] := by
  simp

/-- **The union's equations are those of the builtins that name its theories**: the left
theory's, then `bs`, the right theory's. -/
theorem mem_equations_cons {TSig : GTermSignature} (S : Union S₁ S₂ TSig)
    {bs : List (Model.Builtin TSig)}
    (h : ∀ e, e ∈ EquationalTheory.equations S.right ↔ e ∈ builtinEquations bs) (e) :
    e ∈ EquationalTheory.equations S ↔
      e ∈ builtinEquations ((⟨S.left⟩ : Model.Builtin TSig) :: bs) := by
  show e ∈ EquationalTheory.equations S.left ++ EquationalTheory.equations S.right ↔ _
  rw [List.mem_append, h]
  simp

end Union

end Tamalean.Metatheory.Theories.SymbolNormalizerTheory
