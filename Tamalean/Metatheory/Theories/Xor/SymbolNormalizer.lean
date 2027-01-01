module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theory.BagCountSound
public import Tamalean.Engine.Theory.XorNormalize
public import Tamalean.Engine.Theory.XorTable

/-!
# xor, described per symbol

`perSymbol xr zr` (`Engine/Theory/XorTable.lean`): `xr` is associative and commutative with the
unit `zr`, and two equal atoms cancel (`MergeForm.cancel`); `zr` is kept.
The facts per symbol (`laws`) are the table's (`symbol_normalizer_laws`).  The engine's own
normalizing constructor `xorTop` is the table's at every application (`top_eq`), and its gates
and AC declaration are the table's (`isOpaque_eq`, `acSpec_eq`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.Xor

open Tamalean.Engine.Theories.Xor Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
  Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.SymbolNormalizer

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-! ## The table -/

theorem lookup_xr : (perSymbol xr zr).lookup xr = some (.ac zr (some .cancel)) := by
  simp [SymbolNormalizer.lookup, perSymbol]

private theorem beq_eq (a b : TSig.FunSym) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem isOpaque_eq : (perSymbol xr zr).isOpaque = opaqueGate xr zr := by
  funext f
  simp only [SymbolNormalizer.isOpaque, perSymbol, opaqueGate]
  split <;> simp_all [eq_comm, beq_eq]

theorem acSpec_eq : AC.acSpec₁ xr = (perSymbol xr zr).acSpec := by
  unfold SymbolNormalizer.acSpec AC.acSpec₁ SymbolNormalizer.acDecls perSymbol
  congr 1
  split <;> rfl

/-! ## The facts per symbol -/

/-- **xor's facts per symbol**, from its table. -/
theorem laws : LawfulSymbolNormalizer (perSymbol xr zr) (xorEqs xr zr) (xorRules xr zr) := by
  symbol_normalizer_laws [perSymbol]

/-! ## The engine's normalizer is the table's -/

theorem top_eq : xorTop xr zr = (perSymbol xr zr).top := by
  funext f args
  by_cases hf : f = xr
  · rw [hf, top_of_lookup (lookup_xr xr zr)]
    match args with
    | [a, b] =>
        simp only [xorTop, ite_true, SymbolNorm.apply]
        exact (sum_cancel xr zr a b).symm
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ :: _ => rfl
  · have hx : xorTop xr zr f args = .func f args := by
      match args with
      | [] => rfl
      | [_] => rfl
      | [_, _] => simp [xorTop, hf]
      | _ :: _ :: _ :: _ => rfl
    rw [hx]
    cases hl : (perSymbol xr zr).lookup f with
    | none => exact (top_of_isOpaque (isOpaque_iff.mpr hl) args).symm
    | some k =>
        have hm := mem_of_lookup hl
        simp only [perSymbol, List.mem_cons] at hm
        rcases hm with h | h
        · exact absurd (Prod.mk.inj h).1 hf
        · split at h
          · simp at h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
            exact (top_kept hl args).symm

end Tamalean.Metatheory.Theories.Xor
