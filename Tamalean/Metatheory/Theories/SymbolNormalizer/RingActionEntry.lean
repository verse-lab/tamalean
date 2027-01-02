module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts
public import Tamalean.Metatheory.Theories.DHModule.ClosureExp

/-!
# A table's ring acting on a group merged over its powers: additive Diffie–Hellman's laws

A part that passes the ring action's check (`ringActionAtB`) has additive Diffie–Hellman's eight
entries at its symbols, as `DHModule.perSymbol` states them (`hasEntries_ringAction`).  That table
is lawful, so a larger one normalizes its symbols by it (`top_mono`), whatever else it holds, and
the carrier of a model over the table, with any layer of the model's equations, computes additive
Diffie–Hellman at them (`NormalizedEquationalTheory.ringActionCarrier`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Theories
open Tamalean.Engine.Theories.DHModule (Symbols)
open Tamalean.Metatheory.Theories.DHModule (perSymbol ModSym OverAll)

variable {TSig : GTermSignature}

/-- Additive Diffie–Hellman's table has an entry at each of its symbols. -/
theorem layer_perSymbol {S : Symbols TSig} {f : TSig.FunSym} (hf : ModSym S f) :
    layer (perSymbol S) f = true := by
  rcases hf with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
  · exact layer_of_lookup (DHModule.lookup_add S)
  · exact layer_of_lookup (DHModule.lookup_neg S)
  · exact layer_of_lookup (DHModule.lookup_zero S)
  · exact layer_of_lookup (DHModule.lookup_mult S)
  · exact layer_of_lookup (DHModule.lookup_one S)
  · exact layer_of_lookup (DHModule.lookup_exp S)
  · exact layer_of_lookup (DHModule.lookup_neutral S)
  · exact layer_of_lookup (DHModule.lookup_gmult S)

variable {P : SymbolNormalizer TSig} {syms : List TSig.FunSym}
  {a n z m o e nt g : TSig.FunSym} (h : ringActionAtB P syms a n z m o e nt g = true)

/-- **The part's symbols, as additive Diffie–Hellman's.** -/
def ringActionSymbols : Symbols TSig where
  add := a
  neg := n
  zero := z
  mult := m
  one := o
  exp := e
  neutral := nt
  gmult := g
  distinct := (ringActionAt_of_check h).2.2.2.2.2.2.2.2.1
  arities := (ringActionAt_of_check h).2.2.2.2.2.2.2.2.2.1

include h

/-- **The table has additive Diffie–Hellman's entries** at the part's symbols. -/
theorem hasEntries_ringAction : HasEntries (perSymbol (ringActionSymbols h)) P := by
  obtain ⟨ha, hn, hz, hm, ho, he, hnt, hg, -⟩ := ringActionAt_of_check h
  intro f k hl
  have hm' := mem_of_lookup hl
  simp only [perSymbol, ringActionSymbols, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at hm'
  rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- The part's symbols are additive Diffie–Hellman's. -/
theorem modSym_iff (f : TSig.FunSym) : ModSym (ringActionSymbols h) f ↔ syms.contains f = true := by
  rw [(ringActionAt_of_check h).2.2.2.2.2.2.2.2.2.2 f]
  simp [ModSym, NormalForm.RingSym, ringActionSymbols, or_assoc]

/-- `e` is not associative and commutative in the table: its entry is a root. -/
theorem declFor_ringAction : P.acSpec.declFor e = none := by
  have he := (ringActionAt_of_check h).2.2.2.2.2.1
  cases hd : P.acSpec.declFor e with
  | none => rfl
  | some d =>
      exfalso
      have hhead : d.head = e := by
        have := List.find?_some hd
        simpa using this
      obtain ⟨⟨f, k⟩, hk, hfd⟩ := List.mem_filterMap.mp (AC.declFor_mem P.acSpec hd)
      by_cases hac : k.isAC
      · simp only [hac, ↓reduceIte, Option.some.injEq] at hfd
        subst hfd
        simp only at hhead
        subst hhead
        rw [lookup_of_mem hk] at he
        cases he
        simp [SymbolNorm.isAC] at hac
      · simp [hac] at hfd

variable [Destructors TSig]

/-- **A lawful table with the ring action's part is over additive Diffie–Hellman** at its
symbols. -/
theorem overAll_ringAction {E rules : Equations TSig} (hL : LawfulSymbolNormalizer P E rules) :
    OverAll (rtheory P E rules hL) (ringActionSymbols h) :=
  have hQ := hasEntries_ringAction h
  have hS := DHModule.table_overAll (ringActionSymbols h)
  have hlay : ∀ f, ModSym (ringActionSymbols h) f →
      layer (perSymbol (ringActionSymbols h)) f = true := fun _ => layer_perSymbol
  { topOff := fun f args hf hg => by
      show P.top f args = _
      rw [top_mono (DHModule.laws _) hQ (hlay f hf)]
      exact hS.topOff f args hf hg
    topGmult := fun args ha => by
      show P.top _ args = _
      rw [top_mono (DHModule.laws _) hQ (hlay _ (.inr (.inr (.inr rfl))))]
      exact hS.topGmult args ha
    inTheory := fun f hf => by
      show P.isOpaque f = false
      have := layer_mono hQ (hlay f hf)
      simpa [layer] using this
    expFree := declFor_ringAction h }

end Tamalean.Metatheory.Theories.SymbolNormalizer

namespace Tamalean.Metatheory.Theories.NormalizedEquationalTheory
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Theories.SymbolNormalizer

variable {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  (S : Symbols Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
  (hd : D.DisjointFrom (rtheory S)) {syms : List Sig.FunSym} {a n z m o e nt g : Sig.FunSym}

/-- **The carrier computes additive Diffie–Hellman at a part that passes the ring action's
check**, whatever other parts the table has. -/
theorem ringActionCarrier (h : ringActionAtB (table S) syms a n z m o e nt g = true) :
    DHModule.FullCarrier (carrier S D hd) (ringActionSymbols h) :=
  ⟨_, rfl, (overAll_ringAction h (laws S)).withDestructors D (composable S) hd⟩

end Tamalean.Metatheory.Theories.NormalizedEquationalTheory
