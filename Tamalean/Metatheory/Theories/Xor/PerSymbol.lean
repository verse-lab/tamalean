module

public import Tamalean.Metatheory.Theories.PerSymbol
public import Tamalean.Metatheory.Theory.BagCountSound
public import Tamalean.Engine.Theory.XorNormalize

/-!
# xor, described per symbol

`perSymbol xr zr`: `xr` is associative and commutative with the unit `zr`, and two equal atoms
cancel (`MergeForm.cancel`); `zr` is kept.
The facts per symbol (`laws`) come from the rules `x ⊕ 0 = x` and `x ⊕ x = 0`.  The engine's own
normalizing constructor `xorTop` is the table's at every application (`top_eq`), and its gates
and AC declaration are the table's (`isOpaque_eq`, `shapeSafe_eq`, `acSpec_eq`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.Xor

open Tamalean.Engine.Theories.Xor Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
  Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.PerSymbol

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-- **xor, described per symbol.**  `zr` has an entry of its own unless it is `xr`. -/
def perSymbol : PerSymbol TSig where
  entries := (xr, .ac zr (some .cancel)) :: if xr = zr then [] else [(zr, .kept)]
  nodup := by split <;> simp_all

/-! ## The table -/

theorem lookup_xr : (perSymbol xr zr).lookup xr = some (.ac zr (some .cancel)) := by
  simp [PerSymbol.lookup, perSymbol]

private theorem beq_eq (a b : TSig.FunSym) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem isOpaque_eq : (perSymbol xr zr).isOpaque = opaqueGate xr zr := by
  funext f
  simp only [PerSymbol.isOpaque, perSymbol, opaqueGate]
  split <;> simp_all [eq_comm, beq_eq]

theorem shapeSafe_eq : (perSymbol xr zr).shapeSafe = shapeGate xr := by
  funext f
  simp only [PerSymbol.shapeSafe, perSymbol, shapeGate]
  split <;> simp_all [eq_comm, beq_eq, SymbolNorm.keepsShape]

theorem acSpec_eq : AC.acSpec₁ xr = (perSymbol xr zr).acSpec := by
  unfold PerSymbol.acSpec AC.acSpec₁ PerSymbol.acDecls perSymbol
  congr 1
  split <;> rfl

theorem top_zr : (perSymbol xr zr).top zr [] = .func zr [] := by
  by_cases h : xr = zr
  · subst h; rw [top_of_lookup (lookup_xr xr xr)]; rfl
  · exact top_kept (lookup_of_mem (by simp [perSymbol, h])) []

theorem layer_zr : layer (perSymbol xr zr) zr = true := by
  simp [layer, isOpaque_eq]

/-! ## Equal atoms cancel -/

theorem noMerge_iff {L : List (GTerm TSig)} :
    NoMerge (Merge.cancel (TSig := TSig)) L ↔ L.Nodup := by
  unfold NoMerge List.Nodup
  simp only [cancel_mergeable]

/-- Under the key `[k]`, the atoms add up to `k` when it is there an odd number of times. -/
theorem encAt_eq (k : GTerm TSig) :
    ∀ L : List (GTerm TSig),
      encAt Merge.cancel [k] L = if L.count k % 2 = 1 then some k else none
  | [] => by simp [encAt]
  | v :: vs => by
      rw [encAt_cons, encAt_eq k vs, List.count_cons]
      by_cases hv : v = k
      · subst hv
        simp only [valAt, Merge.cancel, ite_true, beq_self_eq_true]
        by_cases hc : vs.count v % 2 = 1
        · simp [hc, oplus, Nat.add_mod]
        · have : vs.count v % 2 = 0 := by omega
          simp [this, oplus, Nat.add_mod]
      · have : (v == k) = false := by simp [hv]
        simp [valAt, Merge.cancel, hv, this]

/-- No atom has a key other than a singleton. -/
theorem encAt_of_ne (kk : List (GTerm TSig)) (h : ∀ k, kk ≠ [k]) (L : List (GTerm TSig)) :
    encAt Merge.cancel kk L = none :=
  encAt_of_forall fun v _ => by simp [valAt, Merge.cancel, Ne.symm (h v)]

theorem denEq_parity (L : List (GTerm TSig)) : DenEq Merge.cancel (parity L) L := by
  refine ⟨by simp [aliens, Merge.cancel], fun kk => ?_⟩
  by_cases h : ∃ k, kk = [k]
  · obtain ⟨k, rfl⟩ := h
    rw [encAt_eq, encAt_eq, count_parity, Nat.mod_mod]
  · have h' : ∀ k, kk ≠ [k] := fun k hk => h ⟨k, hk⟩
    rw [encAt_of_ne kk h', encAt_of_ne kk h']

/-! ## The facts per symbol -/

theorem eq_nil (a : GTerm TSig) :
    EquationalEq (xorEqs xr zr) (.func xr [a, a]) (.func zr []) := by
  have h := EquationalEq.equation (E := xorEqs xr zr)
    (lhs := (.func xr [.metaVar ⟨0⟩, .metaVar ⟨0⟩] : GTermPattern TSig))
    (rhs := .func zr []) (by simp [xorEqs, xorRules]) (fun _ => a)
  simpa using h

/-- **Merging is cancelling**: two equal atoms add up to `zr`. -/
theorem merge_laws {Q : GTerm TSig → Prop} :
    MergeLaws (Merge.cancel (TSig := TSig)) (xorEqs xr zr) xr zr (layer (perSymbol xr zr)) Q :=
  cancel_laws (by simp [xorEqs, xorRules])

/-- **The sum is the parity of the atoms**, on every pair of terms. -/
theorem sum_eq_parity (a b : GTerm TSig) :
    (Merge.cancel (TSig := TSig)).sum xr zr a b =
      encode xr zr (parity (xflat xr zr a ++ xflat xr zr b)) := by
  unfold Merge.sum
  congr 1
  have hM := merge_laws xr zr (Q := fun _ => True)
  have hT : ∀ L : List (GTerm TSig), ∀ v ∈ L, True := fun _ _ _ => trivial
  have hd := denEq_foldr hM (hT []) (L := xflat xr zr a ++ xflat xr zr b) (hT _)
  rw [List.nil_append] at hd
  exact eq_of_denEq (insertAll_sorted _ sorted_nil) (parity_sorted _)
    (noMerge_perm (perm_insertAll_nil _).symm (noMerge_foldr hM (hT []) (by simp [NoMerge]) (hT _)))
    (noMerge_iff.mpr (parity_nodup _))
    (((DenEq.of_perm hM (perm_insertAll_nil _) (hT _)).trans hd).trans (denEq_parity _).symm)

theorem parity_double (L : List (GTerm TSig)) : parity (L ++ L) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
  have := List.count_pos_iff.mpr hv
  rw [count_parity, List.count_append] at this
  omega

/-- **xor's facts per symbol.** -/
theorem laws : Laws (perSymbol xr zr) (xorEqs xr zr) (xorRules xr zr) where
  equations e := by rw [← acSpec_eq]; exact .rfl
  rules_freshFree := rfl
  inTheory e he := by
    rw [isOpaque_eq]
    simp only [xorEqs, xorRules, Tamalean.Spec.Theories.AC.equations, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [patInTheory, patInTheoryList]
  symbols f k hl := by
    have hm := mem_of_lookup hl
    simp only [perSymbol, List.mem_cons] at hm
    rcases hm with h | h
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      subst f k
      exact ⟨⟨top_zr xr zr, layer_zr xr zr⟩,
        List.mem_append_right _ (by simp [ACU.unitEq, xorRules]), merge_laws xr zr⟩
    · split at h
      · simp at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        trivial
  rules_agree e he σ hσ := by
    simp only [xorRules, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
        norm_func, canon_norm_eq (hσ _), top_zr]
    · exact ac_unit_right (lookup_xr xr zr) (merge_laws xr zr) (hσ _)
    · rw [top_ac (lookup_xr xr zr)]
      show (Merge.cancel (TSig := TSig)).sum xr zr _ _ = _
      rw [sum_eq_parity, parity_double]
      rfl

/-! ## The engine's normalizer is the table's -/

theorem top_eq : xorTop xr zr = (perSymbol xr zr).top := by
  funext f args
  by_cases hf : f = xr
  · rw [hf, top_of_lookup (lookup_xr xr zr)]
    match args with
    | [a, b] =>
        simp only [xorTop, ite_true, SymbolNorm.apply]
        exact (sum_eq_parity xr zr a b).symm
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
