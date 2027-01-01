module

import Tamalean.Metatheory.Theories.Xor.Composable
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# The xor bag law at a combined carrier

For xor with any disjoint destructor set `D` layered on top (`RTheory.withDestructors`, what
the frontend builds for a `builtins: xor` model with `equations:`), the combined normal form
`Nm t` is xor-canonical (`canon_Nm`).  Its summands behave as a **set** with multiplicities
added modulo 2:

* `count_xflat_Nm_xor`: the count of `u` among the summands of `Nm (a ⊕ b)` is the sum of
  its counts in `Nm a` and `Nm b`, modulo 2;
* `xflat_Nm_nodup`, `count_xflat_Nm_le_one`: a normal form's summands are pairwise distinct;
* `Nm_eq_of_xflat_eq`, `Nm_eq_of_mem_iff`, `Nm_eq_of_count_eq`: a normal form is determined by
  its summand list, set or counts.

These are the arithmetic in which a protocol proof solves an xor equation between normal
forms by case analysis on summands (`Tamalean/Examples/Xor/AgreementTag.lean`).  Generic over
`xr zr` and `D`; nothing here mentions a protocol.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

namespace Bag

variable (D : DestructorRules TSig) (hd : D.DisjointFrom (rtheory xr zr))

/-- The combined normalizer (what `GTheory.ofRTheory rtheory` normalizes with). -/
abbrev Nm : GTerm TSig → GTerm TSig := norm (destrTop (rtheory xr zr) D)

theorem xr_not_opaque : (rtheory xr zr).isOpaque xr = false := by
  simp

include hd in
/-- Every combined normal form is xor-canonical. -/
theorem canon_Nm (t : GTerm TSig) : Canon xr zr (Nm xr zr D t) := by
  have h := Normalization.canon_norm (destrTop_topCanon (rtheory xr zr) D (rtheory_composable xr zr) hd) t
  exact (canon_iff xr zr _).mpr (rtheory_top (xr := xr) (zr := zr) ▸ canon_c_to_r (rtheory xr zr) D hd h)

include hd in
/-- At `xr` the combined normalizer is `xorTop` on the normalized arguments. -/
theorem Nm_xor (a b : GTerm TSig) :
    Nm xr zr D (.func xr [a, b]) = xorTop xr zr xr [Nm xr zr D a, Nm xr zr D b] := by
  show norm (destrTop (rtheory xr zr) D) (.func xr [a, b]) = _
  rw [norm_func, destrTop_of_none (rtheory xr zr) D
    (ruleFor_of_inTheory (rtheory xr zr) D hd
      (xr_not_opaque xr zr)), rtheory_top]
  rfl

include hd in
/-- **The bag law**: summand multiplicities add modulo 2. -/
theorem count_xflat_Nm_xor (a b u : GTerm TSig) :
    List.count u (xflat xr zr (Nm xr zr D (.func xr [a, b]))) =
      (List.count u (xflat xr zr (Nm xr zr D a)) +
        List.count u (xflat xr zr (Nm xr zr D b))) % 2 := by
  rw [Nm_xor xr zr D hd]
  exact count_xflat_xorTop (canon_Nm xr zr D hd a) (canon_Nm xr zr D hd b) u

include hd in
/-- A combined normal form's summands are pairwise distinct (it is a *set*). -/
theorem xflat_Nm_nodup (t : GTerm TSig) : (xflat xr zr (Nm xr zr D t)).Nodup :=
  (canon_xflat _ (canon_Nm xr zr D hd t)).2.1

include hd in
/-- Summand counts of a normal form are `0` or `1`. -/
theorem count_xflat_Nm_le_one (t u : GTerm TSig) :
    List.count u (xflat xr zr (Nm xr zr D t)) ≤ 1 :=
  List.nodup_iff_count.mp (xflat_Nm_nodup xr zr D hd t) u

include hd in
/-- **Canonical injectivity**: a normal form is determined by its summand list. -/
theorem Nm_eq_of_xflat_eq {s t : GTerm TSig}
    (h : xflat xr zr (Nm xr zr D s) = xflat xr zr (Nm xr zr D t)) :
    Nm xr zr D s = Nm xr zr D t := by
  rw [← encode_xflat _ (canon_Nm xr zr D hd s),
    ← encode_xflat _ (canon_Nm xr zr D hd t), h]

include hd in
/-- Summand lists are sorted and duplicate-free, so equal *membership* already gives equal
lists — the form in which a bag equation is solved by case analysis. -/
theorem Nm_eq_of_mem_iff {s t : GTerm TSig}
    (h : ∀ u, u ∈ xflat xr zr (Nm xr zr D s) ↔ u ∈ xflat xr zr (Nm xr zr D t)) :
    Nm xr zr D s = Nm xr zr D t := by
  apply Nm_eq_of_xflat_eq xr zr D hd
  have hs := canon_xflat _ (canon_Nm xr zr D hd s)
  have ht := canon_xflat _ (canon_Nm xr zr D hd t)
  exact Tamalean.Metatheory.Sorted.sorted_eq_of_perm hs.1 ht.1
    ((List.perm_ext_iff_of_nodup hs.2.1 ht.2.1).mpr h)

include hd in
/-- …and by its summand *counts*. -/
theorem Nm_eq_of_count_eq {s t : GTerm TSig}
    (h : ∀ u, List.count u (xflat xr zr (Nm xr zr D s)) =
      List.count u (xflat xr zr (Nm xr zr D t))) :
    Nm xr zr D s = Nm xr zr D t := by
  apply Nm_eq_of_mem_iff xr zr D hd
  intro u
  rw [← List.count_pos_iff, ← List.count_pos_iff, h u]

end Bag

end Tamalean.Metatheory.Theories.Xor
