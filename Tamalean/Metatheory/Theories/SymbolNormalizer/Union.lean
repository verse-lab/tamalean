module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Parts

/-!
# Theories whose normalizers are tables, united

Two tables with no symbol in common unite into one table (`union`).  A table the kernel finds made
of primitives, for equations that are, in any order, AC at its AC symbols and the equations its
entries stand for (`tableOkB`), has its laws for them (`laws_of_check`).  So two theories whose
normalizers are tables (`SymbolNormalizerTheory`) are one such theory
(`SymbolNormalizerTheory.Union`): its equations are the two theories', its table is the union of
theirs, and its laws are the kernel's check of the union, with nothing proved per pair of theories.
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
engine's: a model's statements read its theories, each on its own. -/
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

/-- **The two theories side by side**: their equations, one theory's after the other's. -/
instance theory : EquationalTheory (Union S₁ S₂) where
  equations S := EquationalTheory.equations S.left ++ EquationalTheory.equations S.right

/-- **The union's normalizer is the union of the tables**, with the laws the kernel's check
gives. -/
instance normalized : NormalizedEquationalTheory (Union S₁ S₂) :=
  NormalizedEquationalTheory.ofSymbolNormalizer (Symbols := Union S₁ S₂) (P := unionTable)
    fun S => laws_of_check S.ok

instance symbolNormalizerTheory : SymbolNormalizerTheory (Union S₁ S₂) :=
  SymbolNormalizerTheory.ofSymbolNormalizer (Symbols := Union S₁ S₂) (P := unionTable)
    fun S => laws_of_check S.ok

/-- **The union's equations are those of the theories it unites.** -/
theorem mem_equations {TSig : GTermSignature} (S : Union S₁ S₂ TSig) (e) :
    e ∈ EquationalTheory.equations S ↔
      e ∈ EquationalTheory.equations S.left ∨ e ∈ EquationalTheory.equations S.right :=
  List.mem_append

end Union

end Tamalean.Metatheory.Theories.SymbolNormalizerTheory
