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
entries stand for (`tableOkB`), has its laws for them (`laws_of_check`).  The check reads a table
only by lookups that succeed, so two tables it accepts unite into one it accepts (`tableOkB_union`).
So two theories whose tables the check accepts (`TableChecked`) are one such theory
(`NormalizedEquationalTheory.Union`): its equations are the two theories', its table is the union of
theirs, and its laws follow from each theory's check, with nothing checked per pair of theories.
A model over several theories has each as a theory of its own, and the union is its normalizer's
theory: its equations are the theories' (`mem_equations`).  The frontend gives each theory of the
union the slice of the check it passes.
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

/-! ## The check of a union, from each table's -/

/-- `Q` has every entry of `P`. -/
def HasEntries (P Q : SymbolNormalizer TSig) : Prop :=
  ∀ g k, P.lookup g = some k → Q.lookup g = some k

section HasEntries

variable {P Q : SymbolNormalizer TSig} (h : HasEntries P Q)
include h

theorem keptAt_mono {g : TSig.FunSym} (hg : keptAt P g = true) : keptAt Q g = true := by
  rw [keptAt, h _ _ (lookup_of_keptAt hg)]

theorem keptPatB_mono (p : GTermPattern TSig) (hp : keptPatB P p = true) : keptPatB Q p = true :=
  patInTheory_mono (fun g hg => by
    simp only [Bool.not_eq_false'] at hg ⊢; exact keptAt_mono h hg) p hp

theorem simpleRuleB_mono {f : TSig.FunSym} {e : GTermPattern TSig × GTermPattern TSig}
    (he : simpleRuleB P f e = true) : simpleRuleB Q f e = true := by
  obtain ⟨l, r⟩ := e
  simp only [simpleRuleB, Bool.and_eq_true] at he ⊢
  obtain ⟨⟨hl, hr⟩, hm⟩ := he
  refine ⟨⟨?_, keptPatB_mono h r hr⟩, hm⟩
  match l, hl with
  | .func g ps, hl =>
      simp only [Bool.and_eq_true] at hl ⊢
      refine ⟨hl.1, ?_⟩
      rw [patInTheoryList_iff] at hl ⊢
      exact fun q hq => keptPatB_mono h q (hl.2 q hq)

theorem expsEntryB_mono {X : Exponents TSig} (hX : expsEntryB P X = true) :
    expsEntryB Q X = true := by
  cases X with
  | group m i o =>
      simp only [expsEntryB] at hX ⊢
      cases hl : P.lookup m with
      | none => rw [hl] at hX; cases hX
      | some e => rw [hl] at hX; rw [h _ _ hl]; exact hX
  | ring a ng z m o =>
      simp only [expsEntryB] at hX ⊢
      cases hl : P.lookup m with
      | none => rw [hl] at hX; cases hX
      | some e => rw [hl] at hX; rw [h _ _ hl]; exact hX

/-- **The check of an entry holds in every table with the entries it read**: it reads the table
only by lookups that succeed. -/
theorem recognizedB_mono {f : TSig.FunSym} {k : SymbolNorm TSig}
    (hk : recognizedB P f k = true) : recognizedB Q f k = true := by
  have kept : ∀ {g}, keptAt P g = true → keptAt Q g = true := keptAt_mono h
  revert hk
  match k with
  | .kept | .acOnly => intro _; rfl
  | .ac u none | .ac u (some .cancel) => exact kept
  | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) | .group _ _ (some _) | .root (.fn _) =>
      intro hk; cases hk
  | .ac u (some (.linear g n i hh one)) =>
      intro hk
      simp only [recognizedB, Bool.and_eq_true, Bool.or_eq_true] at hk ⊢
      obtain ⟨hu, ⟨⟨⟨hg, hi⟩, ho⟩, hm⟩ | ha⟩ := hk
      · refine ⟨kept hu, .inl ⟨⟨⟨kept hg, hi⟩, ho⟩, ?_⟩⟩
        cases hl : P.lookup hh with
        | none => rw [hl] at hm; cases hm
        | some e => rw [hl] at hm; rw [h _ _ hl]; exact hm
      · refine ⟨kept hu, .inr ?_⟩
        cases hl : P.lookup g with
        | none => rw [hl] at ha; cases ha
        | some e => rw [hl] at ha; rw [h _ _ hl]; exact ha
  | .group i u none =>
      intro hk
      simp only [recognizedB, Bool.and_eq_true] at hk ⊢
      refine ⟨?_, kept hk.2⟩
      have hi := hk.1
      cases hl : P.lookup i with
      | none => rw [hl] at hi; cases hi
      | some e => rw [hl] at hi; rw [h _ _ hl]; exact hi
  | .inverse m u =>
      intro hk
      simp only [recognizedB] at hk ⊢
      cases hl : P.lookup m with
      | none => rw [hl] at hk; cases hk
      | some e => rw [hl] at hk; rw [h _ _ hl]; exact hk
  | .ring a n z o =>
      intro hk
      simp only [recognizedB, Bool.and_eq_true] at hk ⊢
      obtain ⟨⟨⟨ha, ho⟩, hn⟩, har⟩ := hk
      refine ⟨⟨⟨?_, kept ho⟩, hn⟩, har⟩
      cases hl : P.lookup a with
      | none => rw [hl] at ha; cases ha
      | some e => rw [hl] at ha; rw [h _ _ hl]; exact ha
  | .root (.rules rs) =>
      intro hk
      simp only [recognizedB, Bool.and_eq_true, List.all_eq_true] at hk ⊢
      exact ⟨fun e he => simpleRuleB_mono h (hk.1 e he), hk.2⟩
  | .root (.action X n none) =>
      intro hk
      simp only [recognizedB, Bool.and_eq_true] at hk ⊢
      exact ⟨⟨kept hk.1.1, expsEntryB_mono h hk.1.2⟩, hk.2⟩
  | .root (.action X n (some g)) =>
      intro hk
      simp only [recognizedB, Bool.and_eq_true] at hk ⊢
      obtain ⟨⟨hn, hX⟩, ho⟩ := hk
      refine ⟨⟨kept hn, expsEntryB_mono h hX⟩, ?_⟩
      cases hl : P.lookup g with
      | none => rw [hl] at ho; cases ho
      | some e => rw [hl] at ho; rw [h _ _ hl]; exact ho

end HasEntries

variable {P₁ P₂ : SymbolNormalizer TSig} (hn : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup)

theorem hasEntries_union_left : HasEntries P₁ (union P₁ P₂ hn) := fun _ _ hl =>
  lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ (mem_of_lookup hl))

theorem hasEntries_union_right : HasEntries P₂ (union P₁ P₂ hn) := fun _ _ hl =>
  lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_right _ (mem_of_lookup hl))

/-- **Two tables the kernel's check accepts unite into one it accepts.** -/
theorem tableOkB_union {E₁ E₂ : Equations TSig} (h₁ : tableOkB P₁ E₁ = true)
    (h₂ : tableOkB P₂ E₂ = true) : tableOkB (union P₁ P₂ hn) (E₁ ++ E₂) = true := by
  have heq : (union P₁ P₂ hn).acSpec.equations ++ (union P₁ P₂ hn).equations =
      (P₁.acSpec.equations ++ P₂.acSpec.equations) ++ (P₁.equations ++ P₂.equations) := by
    simp [SymbolNormalizer.acSpec, SymbolNormalizer.acDecls, SymbolNormalizer.equations, union,
      AC.ACSpec.equations, List.filterMap_append, List.flatMap_append]
  simp only [tableOkB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h₁ h₂ ⊢
  obtain ⟨⟨r₁, a₁⟩, b₁⟩ := h₁
  obtain ⟨⟨r₂, a₂⟩, b₂⟩ := h₂
  rw [heq]
  refine ⟨⟨fun e he => ?_, fun e he => ?_⟩, fun e he => ?_⟩
  · rcases List.mem_append.mp he with he | he
    · exact recognizedB_mono (hasEntries_union_left hn) (r₁ e he)
    · exact recognizedB_mono (hasEntries_union_right hn) (r₂ e he)
  · rcases List.mem_append.mp he with he | he
    · have := a₁ e he; simp only [List.mem_append] at this ⊢; tauto
    · have := a₂ e he; simp only [List.mem_append] at this ⊢; tauto
  · simp only [List.mem_append] at he ⊢
    rcases he with (he | he) | (he | he)
    · exact .inl (b₁ e (List.mem_append_left _ he))
    · exact .inr (b₂ e (List.mem_append_left _ he))
    · exact .inl (b₁ e (List.mem_append_right _ he))
    · exact .inr (b₂ e (List.mem_append_right _ he))

end Tamalean.Metatheory.Theories.SymbolNormalizer

namespace Tamalean.Metatheory.Theories.NormalizedEquationalTheory
open Tamalean.Engine Tamalean.Metatheory.Theories.SymbolNormalizer

/-- **A theory whose table the kernel's check accepts** for its equations, at every symbols
record. -/
class TableChecked (Symbols : GTermSignature → Type) [NormalizedEquationalTheory Symbols] : Prop
    where
  ok {TSig : GTermSignature} (S : Symbols TSig) :
    tableOkB (table S) (EquationalTheory.equations S) = true

variable (S₁ S₂ : GTermSignature → Type) [NormalizedEquationalTheory S₁]
  [NormalizedEquationalTheory S₂]

/-- **Two theories whose normalizers are tables, side by side**: their symbols, the tables'
symbols distinct.  The engine's: a model's statements read its theories, each on its own. -/
structure Union (TSig : GTermSignature) where
  /-- the first theory's symbols -/
  left : S₁ TSig
  /-- the second theory's symbols -/
  right : S₂ TSig
  /-- the tables' symbols are distinct -/
  nodup : (((table left).entries ++ (table right).entries).map (·.1)).Nodup

namespace Union

variable {S₁ S₂}

/-- The union of the two tables. -/
abbrev unionTable {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : SymbolNormalizer TSig :=
  union (table S.left) (table S.right) S.nodup

/-- **The two theories side by side**: their equations, one theory's after the other's. -/
instance theory : EquationalTheory (Union S₁ S₂) where
  equations S := EquationalTheory.equations S.left ++ EquationalTheory.equations S.right

section Checked

variable [TableChecked S₁] [TableChecked S₂]

/-- The kernel's check accepts the union of the tables, as it accepts each. -/
theorem ok {TSig : GTermSignature} (S : Union S₁ S₂ TSig) :
    tableOkB S.unionTable (EquationalTheory.equations S) = true :=
  tableOkB_union S.nodup (TableChecked.ok S.left) (TableChecked.ok S.right)

/-- **The union's normalizer is the union of the tables**, with the laws the check gives. -/
instance normalized : NormalizedEquationalTheory (Union S₁ S₂) :=
  NormalizedEquationalTheory.ofSymbolNormalizer (Symbols := Union S₁ S₂) (P := unionTable)
    fun S => laws_of_check (ok S)

instance tableChecked : TableChecked (Union S₁ S₂) := ⟨ok⟩

end Checked

/-- **The union's equations are those of the theories it unites.** -/
theorem mem_equations {TSig : GTermSignature} (S : Union S₁ S₂ TSig) (e) :
    e ∈ EquationalTheory.equations S ↔
      e ∈ EquationalTheory.equations S.left ∨ e ∈ EquationalTheory.equations S.right :=
  List.mem_append

end Union

end Tamalean.Metatheory.Theories.NormalizedEquationalTheory
