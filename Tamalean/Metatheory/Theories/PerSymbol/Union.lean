module

public import Tamalean.Metatheory.Theories.PerSymbol.Sub

/-!
# Theories whose normalizers are tables, united

Two tables with no symbol in common unite into one table (`union`), which has each inside it
(`sub_union_left`, `sub_union_right`).  Two tables with their laws, each closed (`closedB`: its
entries read the table only at its own symbols), give the union its laws (`laws_union`), from
`Sub.lean`'s transfer of each table's laws.  So two theories whose normalizers are tables
(`PerSymbolTheory`) are one such theory (`PerSymbolTheory.Union`): its equations and rules are the
two theories', its table is the union of theirs, and its laws are theirs, with the kernel's check
that each table is closed, whatever its entries, and nothing proved per pair of theories.  A model
over several theories names each as a builtin of its own, and the union is its normalizer's
theory: its equations are the builtins' (`mem_equations_cons`).  The frontend gives each theory of
the union the slice of the check it passes, or a united theory's own laws (`sub_left`,
`sub_right`, `PerSymbolTheory.subLayer`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine

variable {TSig : GTermSignature}

/-- **The union of two tables** with no symbol in common. -/
def union (P₁ P₂ : PerSymbol TSig) (h : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup) :
    PerSymbol TSig :=
  ⟨P₁.entries ++ P₂.entries, h⟩

variable {P₁ P₂ : PerSymbol TSig} {h : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup}

theorem lookup_union (f : TSig.FunSym) :
    (union P₁ P₂ h).lookup f = (P₁.lookup f).or (P₂.lookup f) := by
  simp only [PerSymbol.lookup, union, List.find?_append]
  cases P₁.entries.find? fun e => decide (e.1 = f) <;> rfl

theorem sub_union_left : Sub P₁ (union P₁ P₂ h) := fun f k hk => by
  rw [lookup_union, hk]; rfl

theorem sub_union_right : Sub P₂ (union P₁ P₂ h) := fun f k hk => by
  have h₁ : P₁.lookup f = none := by
    cases h₁ : P₁.lookup f with
    | none => rfl
    | some k₁ =>
        have hd := (List.nodup_append.mp (List.map_append ▸ h)).2.2
        exact absurd rfl (hd _ (List.mem_map.mpr ⟨_, mem_of_lookup h₁, rfl⟩) _
          (List.mem_map.mpr ⟨_, mem_of_lookup hk, rfl⟩))
  rw [lookup_union, h₁, hk]; rfl

/-- **Two closed tables with their laws give their union its laws**, for both theories'
equations and rules. -/
theorem laws_union {E₁ E₂ r₁ r₂ : Equations TSig} (h₁ : Laws P₁ E₁ r₁) (h₂ : Laws P₂ E₂ r₂)
    (hc₁ : closedB P₁ = true) (hc₂ : closedB P₂ = true) :
    Laws (union P₁ P₂ h) (E₁ ++ E₂) (r₁ ++ r₂) where
  equations e := by
    have hac : (union P₁ P₂ h).acSpec.equations =
        P₁.acSpec.equations ++ P₂.acSpec.equations := by
      simp [PerSymbol.acSpec, PerSymbol.acDecls, AC.ACSpec.equations, union,
        List.filterMap_append, List.flatMap_append]
    rw [hac, List.mem_append, h₁.equations, h₂.equations]
    simp only [List.mem_append]
    tauto
  rules_freshFree := by
    simp only [Equations.freshFree, List.all_append, Bool.and_eq_true]
    exact ⟨h₁.rules_freshFree, h₂.rules_freshFree⟩
  inTheory e he := by
    have hmono : ∀ {Q : PerSymbol TSig}, Sub Q (union P₁ P₂ h) →
        ∀ f, Q.isOpaque f = false → (union P₁ P₂ h).isOpaque f = false := fun hs f hf => by
      obtain ⟨k, hk⟩ := lookup_of_layer (P := _) (by simpa [layer] using hf)
      exact isOpaque_of_lookup (hs f k hk)
    rcases List.mem_append.mp he with he | he
    · exact ⟨patInTheory_mono (hmono sub_union_left) _ (h₁.inTheory e he).1,
        patInTheory_mono (hmono sub_union_left) _ (h₁.inTheory e he).2⟩
    · exact ⟨patInTheory_mono (hmono sub_union_right) _ (h₂.inTheory e he).1,
        patInTheory_mono (hmono sub_union_right) _ (h₂.inTheory e he).2⟩
  symbols f k hk := by
    cases hf₁ : P₁.lookup f with
    | some k₁ =>
        obtain rfl : k₁ = k := Option.some.inj ((sub_union_left (h := h) f k₁ hf₁).symm.trans hk)
        exact symbolLaws_sub sub_union_left hc₁ (List.subset_append_left _ _) hf₁
          (h₁.symbols f k₁ hf₁)
    | none =>
        have hf₂ : P₂.lookup f = some k := by rw [lookup_union, hf₁] at hk; exact hk
        exact symbolLaws_sub sub_union_right hc₂ (List.subset_append_right _ _) hf₂
          (h₂.symbols f k hf₂)
  rules_agree e he σ hσ := by
    rcases List.mem_append.mp he with he | he
    · exact agree_sub sub_union_left hc₁ h₁ he σ hσ
    · exact agree_sub sub_union_right hc₂ h₂ he σ hσ

end Tamalean.Metatheory.Theories.PerSymbol

namespace Tamalean.Metatheory.Theories.PerSymbolTheory
open Tamalean.Engine Tamalean.Metatheory.Theories.PerSymbol

variable (S₁ S₂ : GTermSignature → Type) [NormalizedEquationalTheory S₁] [PerSymbolTheory S₁]
  [NormalizedEquationalTheory S₂] [PerSymbolTheory S₂]

/-- **Two theories whose normalizers are tables, side by side**: their symbols, the tables'
symbols distinct, and each table closed.  The engine's: a model's statements read its theories,
one builtin each. -/
structure Union (TSig : GTermSignature) where
  /-- the first theory's symbols -/
  left : S₁ TSig
  /-- the second theory's symbols -/
  right : S₂ TSig
  nodup : (((table left).entries ++ (table right).entries).map (·.1)).Nodup
  ok : (closedB (table left) && closedB (table right)) = true

namespace Union

variable {S₁ S₂}

/-- The union of the two tables. -/
abbrev unionTable {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : PerSymbol TSig :=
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

/-- The two theories' rules. -/
abbrev unionRules {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : Equations TSig :=
  rules S.left ++ rules S.right

/-- **The union's laws**: the two theories'. -/
theorem unionLaws {TSig : GTermSignature} [Destructors TSig] (S : Union S₁ S₂ TSig) :
    PerSymbol.Laws (unionTable S)
      (EquationalTheory.equations S.left ++ EquationalTheory.equations S.right) (unionRules S) :=
  have ⟨hc₁, hc₂⟩ := Bool.and_eq_true_iff.mp S.ok
  laws_union (laws S.left) (laws S.right) hc₁ hc₂

/-- **The union's normalizer is the union of the tables**, with the two theories' laws. -/
instance normalized : NormalizedEquationalTheory (Union S₁ S₂) :=
  NormalizedEquationalTheory.ofPerSymbol (Symbols := Union S₁ S₂) unionTable unionRules unionLaws

instance perSymbolTheory : PerSymbolTheory (Union S₁ S₂) :=
  PerSymbolTheory.ofPerSymbol (Symbols := Union S₁ S₂) unionTable unionRules unionLaws

/-- The first theory's table is inside the union's. -/
theorem sub_left {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : Sub (table S.left) (table S) :=
  sub_union_left

/-- So is the second's. -/
theorem sub_right {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : Sub (table S.right) (table S) :=
  sub_union_right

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

end Tamalean.Metatheory.Theories.PerSymbolTheory
