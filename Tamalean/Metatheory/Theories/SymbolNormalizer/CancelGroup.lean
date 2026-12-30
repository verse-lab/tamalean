module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Laws
public import Tamalean.Metatheory.Theory.BagCountSound
public import Tamalean.Metatheory.Theory.SortedInsertSound
public import Tamalean.Metatheory.Theories.Xor.Algebra

/-!
# A table's cancelling entry: xor's normal forms, and the group it records

An entry `op ↦ .ac u (some .cancel)` sums by cancelling equal atoms: the sum is the parity of the
atoms (`sum_cancel`), so the table's step at `op` is the engine's `xorTop` (`top_cancel`), whatever
else the table holds, and a term canonical for the table is canonical for xor (`canon_xorTop`).
With `u` kept, the entry is a group whose every element is its own inverse, with its law and
degree law (`cancel_law`, `cancel_degreeLaw`), which the table records (`SymbolNormalizer.groups`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Theories.Xor Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
  Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization

variable {TSig : GTermSignature}

/-! ## Equal atoms cancel -/

section Laws

variable {E : Equations TSig} {f u : TSig.FunSym} {inT : TSig.FunSym → Bool}
open GTermPattern (x)

theorem cancel_mergeable {a b : GTerm TSig} :
    Mergeable (Merge.cancel (TSig := TSig)) a b ↔ a = b := by
  constructor
  · rintro ⟨k, ha, hb⟩
    simp only [Merge.cancel, Option.some.injEq] at ha hb
    exact List.singleton_inj.mp (ha.trans hb.symm)
  · rintro rfl; exact ⟨[a], rfl, rfl⟩

/-- **Cancelling has the laws of a merge**: two equal atoms equal the unit by `f(x, x) = u`. -/
theorem cancel_laws {Q : GTerm TSig → Prop}
    (he : ((.func f [x, x], .func u []) : GTermPattern TSig × GTermPattern TSig) ∈ E) :
    MergeLaws (Merge.cancel (TSig := TSig)) E f u inT Q where
  equal a b hab := by
    obtain rfl := cancel_mergeable.mp hab
    show EquationalEq E (.func f [a, a]) (.func u [])
    simpa using EquationalEq.equation he (fun _ => a)
  closed _ _ _ _ _ _ h := by cases h
  key_combine _ _ _ _ _ _ _ _ h := by cases h
  comm _ _ _ _ _ := rfl
  assoc a b c k _ _ _ ha hb hc := by
    simp only [Merge.cancel, Option.some.injEq] at ha hc
    obtain rfl := List.singleton_inj.mp (ha.trans hc.symm)
    rfl
  atom _ _ _ _ _ _ h := by cases h
  layer _ _ _ _ h := by cases h

end Laws

theorem noMerge_cancel_iff {L : List (GTerm TSig)} :
    NoMerge (Merge.cancel (TSig := TSig)) L ↔ L.Nodup := by
  unfold NoMerge List.Nodup
  simp only [cancel_mergeable]

/-- Under the key `[k]`, the atoms add up to `k` when it is there an odd number of times. -/
theorem encAt_cancelKey (k : GTerm TSig) :
    ∀ L : List (GTerm TSig),
      encAt Merge.cancel [k] L = if L.count k % 2 = 1 then some k else none
  | [] => by simp [encAt]
  | v :: vs => by
      rw [encAt_cons, encAt_cancelKey k vs, List.count_cons]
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
theorem encAt_cancelKey_of_ne (kk : List (GTerm TSig)) (h : ∀ k, kk ≠ [k]) (L : List (GTerm TSig)) :
    encAt Merge.cancel kk L = none :=
  encAt_of_forall fun v _ => by simp [valAt, Merge.cancel, Ne.symm (h v)]

theorem denEq_parity (L : List (GTerm TSig)) : DenEq Merge.cancel (parity L) L := by
  refine ⟨by simp [aliens, Merge.cancel], fun kk => ?_⟩
  by_cases h : ∃ k, kk = [k]
  · obtain ⟨k, rfl⟩ := h
    rw [encAt_cancelKey, encAt_cancelKey, count_parity, Nat.mod_mod]
  · have h' : ∀ k, kk ≠ [k] := fun k hk => h ⟨k, hk⟩
    rw [encAt_cancelKey_of_ne kk h', encAt_cancelKey_of_ne kk h']

/-- **The sum by cancelling is the parity of the atoms**, on every pair of terms. -/
theorem sum_cancel (op u : TSig.FunSym) (a b : GTerm TSig) :
    (Merge.cancel (TSig := TSig)).sum op u a b =
      encode op u (parity (xflat op u a ++ xflat op u b)) := by
  unfold Merge.sum
  congr 1
  have hM : MergeLaws (Merge.cancel (TSig := TSig)) ((SymbolNorm.ac u (some .cancel)).equations op)
      op u (fun _ => true) (fun _ => True) :=
    cancel_laws (by simp [SymbolNorm.equations, MergeForm.equation])
  have hT : ∀ L : List (GTerm TSig), ∀ v ∈ L, True := fun _ _ _ => trivial
  have hd := denEq_foldr hM (hT []) (L := xflat op u a ++ xflat op u b) (hT _)
  rw [List.nil_append] at hd
  exact eq_of_denEq (insertAll_sorted _ sorted_nil) (parity_sorted _)
    (noMerge_perm (perm_insertAll_nil _).symm (noMerge_foldr hM (hT []) (by simp [NoMerge]) (hT _)))
    (noMerge_cancel_iff.mpr (parity_nodup _))
    (((DenEq.of_perm hM (perm_insertAll_nil _) (hT _)).trans hd).trans (denEq_parity _).symm)

/-! ## The table's step at a cancelling entry -/

variable {P : SymbolNormalizer TSig} {op u : TSig.FunSym}

/-- **A cancelling entry normalizes as xor**, whatever else the table holds. -/
theorem top_cancel (hop : P.lookup op = some (.ac u (some .cancel))) (args : List (GTerm TSig)) :
    P.top op args = xorTop op u op args := by
  match args with
  | [a, b] =>
      rw [top_of_lookup hop]
      simp only [xorTop, ite_true, SymbolNorm.apply]
      exact sum_cancel op u a b
  | [] => rw [top_ac_of_length hop (by simp)]; rfl
  | [_] => rw [top_ac_of_length hop (by simp)]; rfl
  | _ :: _ :: _ :: _ => rw [top_ac_of_length hop (by simp)]; rfl

theorem xorTop_of_ne {f : TSig.FunSym} (hf : f ≠ op) (args : List (GTerm TSig)) :
    xorTop op u f args = .func f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [_, _] => simp [xorTop, hf]
  | _ :: _ :: _ :: _ => rfl

/-- **A term canonical for the table is canonical for xor** at the cancelling entry. -/
theorem canon_xorTop (hop : P.lookup op = some (.ac u (some .cancel))) :
    ∀ {t : GTerm TSig}, Normalization.Canon P.top t → Normalization.Canon (xorTop op u) t
  | .fresh _, _ => trivial
  | .const _, _ => trivial
  | .func g bs, h => by
      obtain ⟨hbs, hfix⟩ := canon_func.mp h
      refine canon_func.mpr ⟨fun b hb => canon_xorTop hop (hbs b hb), ?_⟩
      by_cases hg : g = op
      · subst hg
        rw [← top_cancel hop]
        exact hfix
      · exact xorTop_of_ne hg bs

/-! ## The group of a cancelling entry -/

section Group

variable (hc : ∀ t, Normalization.Canon P.top (norm P.top t))
  (hop : P.lookup op = some (.ac u (some .cancel))) (hu : P.lookup u = some .kept)

include hc hop in
theorem canon_norm_cancel (t : GTerm TSig) : Xor.Canon op u (norm P.top t) :=
  (Xor.canon_iff op u _).mpr (canon_xorTop hop (hc t))

include hop in
theorem norm_cancel_op (a b : GTerm TSig) :
    norm P.top (.func op [a, b]) = xorTop op u op [norm P.top a, norm P.top b] := by
  rw [norm_func]; exact top_cancel hop _

include hu in
theorem norm_cancel_unit : norm P.top (.func u []) = .func u [] := by
  rw [norm_func]; exact top_kept hu _

include hc hop in
/-- Summand multiplicities add modulo 2. -/
theorem count_norm_cancel (a b x : GTerm TSig) :
    (xflat op u (norm P.top (.func op [a, b]))).count x =
      ((xflat op u (norm P.top a)).count x + (xflat op u (norm P.top b)).count x) % 2 := by
  rw [norm_cancel_op hop]
  exact Xor.count_xflat_xorTop (canon_norm_cancel hc hop a) (canon_norm_cancel hc hop b) x

include hc hop in
theorem count_norm_cancel_le_one (t x : GTerm TSig) :
    (xflat op u (norm P.top t)).count x ≤ 1 :=
  List.nodup_iff_count.mp (Xor.canon_xflat _ (canon_norm_cancel hc hop t)).2.1 x

include hc hop in
/-- A normal form is determined by its summand counts. -/
theorem norm_eq_of_count_cancel {s t : GTerm TSig}
    (h : ∀ x, (xflat op u (norm P.top s)).count x = (xflat op u (norm P.top t)).count x) :
    norm P.top s = norm P.top t := by
  have hs := Xor.canon_xflat _ (canon_norm_cancel hc hop s)
  have ht := Xor.canon_xflat _ (canon_norm_cancel hc hop t)
  rw [← Xor.encode_xflat _ (canon_norm_cancel hc hop s),
    ← Xor.encode_xflat _ (canon_norm_cancel hc hop t)]
  congr 1
  exact sorted_eq_of_perm hs.1 ht.1 ((List.perm_ext_iff_of_nodup hs.2.1 ht.2.1).mpr fun x => by
    rw [← List.count_pos_iff, ← List.count_pos_iff, h x])

include hc hop hu in
/-- **The law of a cancelling entry's group**, every element its own inverse, by summand
counts. -/
theorem cancel_law : (⟨op, none, u, []⟩ : SymbolGroup TSig).Law (norm P.top) := by
  have cnt := count_norm_cancel hc hop
  have le := count_norm_cancel_le_one hc hop
  have ext := @norm_eq_of_count_cancel _ _ _ _ hc hop
  have h0 : ∀ x, (xflat op u (norm P.top (.func u []))).count x = 0 := fun x => by
    rw [norm_cancel_unit hu]
    show (xflat op u (zeroT u)).count x = 0
    rw [Xor.xflat_zero]; rfl
  refine ⟨fun a => ext fun x => ?_, fun a b => ext fun x => ?_, fun a => ext fun x => ?_,
    fun a b => ext fun x => ?_, fun a b c => ext fun x => ?_⟩ <;>
    simp only [SymbolGroup.mulT, SymbolGroup.invT, SymbolGroup.unitT]
  · rw [cnt, h0]; omega
  · rw [cnt, cnt]; have := le a x; have := le b x; omega
  · rw [cnt, h0]; have := le a x; omega
  · rw [cnt, cnt]; omega
  · rw [cnt, cnt, cnt, cnt]; omega

include hc hop hu in
/-- **The degree law of a cancelling entry's group.** -/
theorem cancel_degreeLaw : (⟨op, none, u, []⟩ : SymbolGroup TSig).DegreeLaw (norm P.top) :=
  Xor.degreeLaw_of_count (count_norm_cancel hc hop) (norm_cancel_unit hu)

end Group

end Tamalean.Metatheory.Theories.SymbolNormalizer
