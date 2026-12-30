module

public import Tamalean.Metatheory.Theories.SymbolNormalizer

/-!
# Lawful tables with entries that give their symbols no search moves

An entry given by a function has no patterns to compute search moves from
(`SymbolNormalizer.withoutMoves`), so the frontend rejects a model over these theories
(`Test/Frontend/TableMoves.lean`), though their tables have their laws: each has those of a twin
table of the builder's primitives, since the two normalize alike.

* `FnMerge`: a sum whose merge is a function, one that never merges (`noKeys`), twin of the sum
  without a merge;
* `RootFn`: rules at the root given by a function, one that never rewrites, twin of a kept symbol.

A group entry whose inverse and unit are not the table's has no laws (`SymbolLaws`), so no lawful
table has one.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.NoMoves

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Normalization
open GTermPattern (x)

variable {TSig : GTermSignature}

/-! ## A sum whose merge is a function -/

namespace FnMerge

/-- The two symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  fsum : TSig.FunSym
  fzero : TSig.FunSym
  distinct : [fsum, fzero].Nodup
  arities : [fsum, fzero].map TSig.funArity = [2, 0]

def fsum : Decl := ⟨"fsum", 2⟩
def fzero : Decl := ⟨"fzero", 0⟩

/-- **The theory**: AC for `fsum`, with the unit `fzero`. -/
def theory : Theory where
  decls := [fsum, fzero]
  equations := Theories.AC.equations fsum.sym ++ [(.func fsum.sym [x, .func fzero.sym []], x)]

instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.fsum ++ [(.func S.fsum [x, .func S.fzero []], x)]

instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ fsum.sym, ρ fzero.sym, ι.nodup_map (l := [fsum.sym, fzero.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

variable (S : Symbols TSig)

/-- **The normalizer**: the merge a function that never merges. -/
def perSymbol : SymbolNormalizer TSig where
  entries := [(S.fsum, .ac S.fzero (some (.fn noKeys))), (S.fzero, .kept)]
  nodup := S.distinct

/-- The table with no merge. -/
def twin : SymbolNormalizer TSig where
  entries := [(S.fsum, .ac S.fzero none), (S.fzero, .kept)]
  nodup := S.distinct

theorem twin_laws : LawfulSymbolNormalizer (twin S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [twin]

theorem lookup_cases {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (perSymbol S).lookup f = some k) :
    (k = .ac S.fzero (some (.fn noKeys)) ∧ (twin S).lookup f = some (.ac S.fzero none)) ∨
      ((twin S).lookup f = some k ∧ k = .kept) := by
  have hm := mem_of_lookup h
  simp only [perSymbol, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, lookup_of_mem (by simp [twin])⟩
  · exact .inr ⟨lookup_of_mem (by simp [twin]), rfl⟩

theorem lookup_none {f : TSig.FunSym} (h : (perSymbol S).lookup f = none) :
    (twin S).lookup f = none :=
  isOpaque_iff.mp ((rfl : (perSymbol S).isOpaque = (twin S).isOpaque) ▸ isOpaque_iff.mpr h)

theorem top_eq : (perSymbol S).top = (twin S).top := by
  funext g args
  cases hl : (perSymbol S).lookup g with
  | none => unfold SymbolNormalizer.top; rw [hl, lookup_none S hl]
  | some k =>
      rcases lookup_cases S hl with ⟨rfl, hl'⟩ | ⟨hl', rfl⟩
      · match args with
        | [a, b] => rw [top_ac hl, top_ac hl']; rfl
        | [] | [_] | _ :: _ :: _ :: _ =>
            rw [top_ac_of_length hl (by simp), top_ac_of_length hl' (by simp)]
      · rw [top_of_lookup hl, top_of_lookup hl']
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

/-- **The normalizer's laws**: those of the table with no merge. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  have hL := twin_laws S
  have heq : (perSymbol S).equations = (twin S).equations := rfl
  refine ⟨fun e => by rw [heq]; exact hL.equations e, heq ▸ hL.rules_freshFree, hL.inTheory,
    fun f k hl => ?_, fun e he σ hσ => ?_⟩
  · rcases lookup_cases S hl with ⟨rfl, hl'⟩ | ⟨-, rfl⟩
    · have hs := hL.symbols _ _ hl'
      simp only [SymbolLaws] at hs ⊢
      rw [top_eq]
      exact hs
    · trivial
  · rw [top_eq] at hσ ⊢
    exact hL.rules_agree e (heq ▸ he) σ hσ

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

end FnMerge

/-! ## Rules at the root given by a function -/

namespace RootFn

/-- The three symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  rsum : TSig.FunSym
  rzero : TSig.FunSym
  rf : TSig.FunSym
  distinct : [rsum, rzero, rf].Nodup
  arities : [rsum, rzero, rf].map TSig.funArity = [2, 0, 1]

def rsum : Decl := ⟨"rsum", 2⟩
def rzero : Decl := ⟨"rzero", 0⟩
def rf : Decl := ⟨"rf", 1⟩

/-- **The theory**: AC for `rsum`, with the unit `rzero`, and `rf` free. -/
def theory : Theory where
  decls := [rsum, rzero, rf]
  equations := Theories.AC.equations rsum.sym ++ [(.func rsum.sym [x, .func rzero.sym []], x)]

instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.rsum ++ [(.func S.rsum [x, .func S.rzero []], x)]

instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ rsum.sym, ρ rzero.sym, ρ rf.sym,
      ι.nodup_map (l := [rsum.sym, rzero.sym, rf.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

variable (S : Symbols TSig)

/-- **The normalizer**: `rf`'s rules at the root a function that never rewrites. -/
def perSymbol : SymbolNormalizer TSig where
  entries := [(S.rsum, .ac S.rzero none), (S.rzero, .kept), (S.rf, .root (.fn fun _ => none))]
  nodup := S.distinct

/-- The table with `rf` kept. -/
def twin : SymbolNormalizer TSig where
  entries := [(S.rsum, .ac S.rzero none), (S.rzero, .kept), (S.rf, .kept)]
  nodup := S.distinct

theorem twin_laws : LawfulSymbolNormalizer (twin S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [twin]

theorem lookup_cases {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (perSymbol S).lookup f = some k) :
    (k = .root (.fn fun _ => none) ∧ (twin S).lookup f = some .kept) ∨
      ((twin S).lookup f = some k ∧ (k = .kept ∨ k = .ac S.rzero none)) := by
  have hm := mem_of_lookup h
  simp only [perSymbol, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨lookup_of_mem (by simp [twin]), .inr rfl⟩
  · exact .inr ⟨lookup_of_mem (by simp [twin]), .inl rfl⟩
  · exact .inl ⟨rfl, lookup_of_mem (by simp [twin])⟩

theorem lookup_none {f : TSig.FunSym} (h : (perSymbol S).lookup f = none) :
    (twin S).lookup f = none :=
  isOpaque_iff.mp ((rfl : (perSymbol S).isOpaque = (twin S).isOpaque) ▸ isOpaque_iff.mpr h)

theorem top_eq : (perSymbol S).top = (twin S).top := by
  funext g args
  cases hl : (perSymbol S).lookup g with
  | none => unfold SymbolNormalizer.top; rw [hl, lookup_none S hl]
  | some k =>
      rcases lookup_cases S hl with ⟨rfl, hl'⟩ | ⟨hl', rfl | rfl⟩ <;>
        rw [top_of_lookup hl, top_of_lookup hl'] <;>
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

/-- **The normalizer's laws**: those of the table with `rf` kept, and `rf`'s rule never applies. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  have hL := twin_laws S
  have heq : (perSymbol S).equations = (twin S).equations := rfl
  refine ⟨fun e => by rw [heq]; exact hL.equations e, heq ▸ hL.rules_freshFree, hL.inTheory,
    fun f k hl => ?_, fun e he σ hσ => ?_⟩
  · rcases lookup_cases S hl with ⟨rfl, -⟩ | ⟨hl', rfl | rfl⟩
    · exact ⟨fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    · trivial
    · have hs := hL.symbols _ _ hl'
      simp only [SymbolLaws] at hs ⊢
      rw [top_eq]
      exact hs
  · rw [top_eq] at hσ ⊢
    exact hL.rules_agree e (heq ▸ he) σ hσ

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

end RootFn

end Tamalean.Test.Theories.NoMoves
