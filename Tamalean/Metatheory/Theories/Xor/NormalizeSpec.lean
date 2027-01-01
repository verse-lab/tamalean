module

public import Tamalean.Metatheory.Theories.Xor.Algebra
import Tamalean.Metatheory.Theory.RTheorySound
public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Metatheory.Theories.Xor.SymbolNormalizer
import Tamalean.Metatheory.Theory.BagCountSound
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# xor as a rewrite theory

`rtheory xr zr` is xor's table's rewrite theory (`Xor.SymbolNormalizer`), with the table's records,
among them the group of xor, by which the plan checker solves an equation between sums for a
metavariable (`Reduction.solveFor`).  Its normalizing constructor is the engine's `xorTop`
(`rtheory_top`), whose algebra is in `Xor.Algebra`.
-/

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Engine.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

variable {xr zr}

/-- xor-canonical terms (and their atoms) are AC-canonical. -/
theorem canon_ac : ∀ t : GTerm TSig, Canon xr zr t →
    AC.Canon (AC.acSpec₁ xr) t ∧ ∀ u ∈ xflat xr zr t, AC.Canon (AC.acSpec₁ xr) u :=
  ACU.canon_ac (fun f args h => ((canon_func f args).mp h).1)
    (fun t h => (canon_xflat t h).1) encode_xflat

variable (xr zr) in
/-- **xor as a rewrite theory modulo AC**: its table's (`SymbolNormalizer.rtheory`), with the
table's records (the group of xor among them). -/
abbrev rtheory : RTheory TSig := SymbolNormalizer.rtheory (perSymbol xr zr) _ _ (laws xr zr)

/-- Its normalizing constructor is xor's (`top_eq`). -/
theorem rtheory_top : (rtheory xr zr).top = xorTop xr zr := (top_eq xr zr).symm

/-- Its theory's symbols are `xr` and `zr`. -/
@[simp] theorem rtheory_isOpaque : (rtheory xr zr).isOpaque = opaqueGate xr zr := isOpaque_eq xr zr

theorem rtheory_rNorm : (rtheory xr zr).rNorm = xorNorm (TSig := TSig) xr zr := by
  rw [xorNorm, ← rtheory_top]; rfl

end Tamalean.Metatheory.Theories.Xor
