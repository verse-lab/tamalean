module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
public import Tamalean.Metatheory.Theories.SymbolNormalizer.GroupMerge
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Linear
public import Tamalean.Metatheory.Theories.SymbolNormalizer.RTheory
public import Tamalean.Metatheory.Theories.SymbolNormalizer.NonCancelling
public import Tamalean.Metatheory.Theories.Group.MergedSlice

/-!
# A table's group entry with a linear merge: the merged group's laws

An entry `op ↦ .group i u (some (.linear C n j h none))`, with `i ↦ .inverse op u`, `u ↦ .kept`,
`C ↦` the unit rule `C(…e…) ⇒ u` and `h ↦ .group hi e none` with its inverse and unit: the
ciphertexts of additively homomorphic encryption, `hadd`, `hneg`, `hzero` over `henc` and `padd`.
Whatever else the table holds, the carrier of a model over it, with any layer of the model's
equations, is a carrier with the merged group (`mergedCarrier_withDestructors`):

* normal forms are the Lankford forms of good bags (`SymbolNormalizer.GroupMerge`'s canonical forms),
  whose atoms with a key are `C` at a key and a value normal for `h`, not `e`;
* in a product, the atom with a key `k` is the merge of the factors' atoms with `k`, whose value is
  the sum of theirs by `h` (`MEquiv`), so coefficients add;
* the inverse's coefficients follow from the group's law `op(x, i(x)) = u`, which the normalizer
  respects (`cert`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine Tamalean.Metatheory Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Engine.Theories.DHGroup
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.Group
open Tamalean.Metatheory.Theories.Group (gcoefT_eq LowerCanon)

variable {TSig : GTermSignature}

/-! ## Keys -/

section Keys

variable {base : NormConstructor TSig} {u C h : TSig.FunSym} {n j : Nat}

theorem linear_key (t : GTerm TSig) :
    (Merge.linear base u C n j h none).key t = keyOf C n j t := by
  simp only [Merge.linear, keyOf, linSplit]
  cases gSplit C n j t <;> simp

/-- In a list with at most one atom per key, the merge at a key is the atom with it. -/
theorem encAt_eq_find :
    ∀ {L : List (GTerm TSig)}, NoMerge (Merge.linear base u C n j h none) L → ∀ k,
      encAt (Merge.linear base u C n j h none) k L = L.find? fun w => keyOf C n j w == some k
  | [], _, _ => rfl
  | v :: vs, hn, k => by
      unfold NoMerge at hn
      rw [List.pairwise_cons] at hn
      have ih := encAt_eq_find hn.2 k
      simp only [encAt, valAt, linear_key, List.find?_cons]
      by_cases hv : keyOf C n j v = some k
      · have hnone : encAt (Merge.linear base u C n j h none) k vs = none := by
          rw [ih, List.find?_eq_none]
          intro w hw hwk
          simp only [beq_iff_eq] at hwk
          exact hn.1 w hw ⟨k, by rw [linear_key, hv], by rw [linear_key, hwk]⟩
        simp [hv, hnone, oplus]
      · have hb : (keyOf C n j v == some k) = false := by simpa using hv
        simp [hv, ih, oplus, hb]

/-- In a list without two atoms with one key, at most one has the key `k`. -/
theorem filter_key_le_one :
    ∀ {L : List (GTerm TSig)}, NoMerge (Merge.linear base u C n j h none) L → ∀ k,
      (L.filter fun w => keyOf C n j w == some k).length ≤ 1
  | [], _, _ => by simp
  | v :: vs, hn, k => by
      unfold NoMerge at hn
      rw [List.pairwise_cons] at hn
      by_cases hv : keyOf C n j v = some k
      · have h0 : (vs.filter fun w => keyOf C n j w == some k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro w hw hwk
          simp only [beq_iff_eq] at hwk
          exact hn.1 w hw ⟨k, by rw [linear_key, hv], by rw [linear_key, hwk]⟩
        simp [hv, h0]
      · simp only [List.filter_cons, hv, beq_iff_eq, ↓reduceIte]
        exact filter_key_le_one hn.2 k

end Keys

/-! ## The model's carrier -/

section Model

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {P : SymbolNormalizer Sig.toGTermSignature} {E rules : Equations Sig.toGTermSignature}
  (hL : LawfulSymbolNormalizer P E rules) (D : DestructorRules Sig.toGTermSignature)
  (hc : (rtheory P E rules hL).Composable) (hd : D.DisjointFrom (rtheory P E rules hL))
  {op i u C h hi e : Sig.FunSym} {n j : Nat}
  (hop : P.lookup op = some (.group i u (some (.linear C n j h none))))
  (hinv : P.lookup i = some (.inverse op u)) (hu : P.lookup u = some .kept)
  (hC : P.lookup C = some (.root (.rules [unitRule C n j e u])))
  (hh : P.lookup h = some (.group hi e none)) (hhi : P.lookup hi = some (.inverse h e))
  (hj : j < n)

include hC hj in
/-- `C` with the unit rule at arguments of arity `n`: `u` where the value is `e`, itself
otherwise. -/
theorem baseTop_C {args : List Sig.GTerm} (hl : args.length = n) :
    P.baseTop C args =
      if args[j]? = some (.func e []) then .func u [] else .func C args := by
  have hjl : j < args.length := by omega
  have hk : (args.eraseIdx j).length + 1 = n := by
    rw [List.length_eraseIdx_of_lt hjl]; omega
  have := baseTop_unitRule (P := P) hC hj hk (args[j]'hjl)
  rw [argPut_eraseIdx (List.getElem?_eq_getElem hjl)] at this
  rw [this, List.getElem?_eq_getElem hjl]
  simp

/-- The value's coefficient at `y` of an atom, zero for none. -/
def valCoef (h hi e : Sig.FunSym) (y : Sig.GTerm) : Option Sig.GTerm → Int
  | some w => coef h hi e y (valOf C n j w)
  | none => 0

theorem coefM_inr (k : List Sig.GTerm) (y t : Sig.GTerm) :
    coefM op i u C n j h hi e (.inr (k, y)) t =
      valCoef (C := C) (n := n) (j := j) h hi e y (atomAt op i u C n j k t) := by
  cases hw : atomAt op i u C n j k t <;> simp [coefM, valCoef, hw, gcoefT_eq]

include hL hd hop hinv hu hC hh hhi hj in
/-- **Coefficients add in a product.** -/
theorem coefM_mul {a b : Sig.GTerm}
    (ha : (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules hL) D hc hd)).normTerm a =
      a)
    (hb : (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules hL) D hc hd)).normTerm b =
      b)
    (x : MIdx Sig.toGTermSignature) :
    coefM op i u C n j h hi e x
        ((GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules hL) D hc hd)).normTerm
          (.func op [a, b])) =
      coefM op i u C n j h hi e x a + coefM op i u C n j h hi e x b := by
  set T := GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules hL) D hc hd) with hT
  set M := Merge.linear P.baseTop u C n j h none with hMdef
  set neg := groupNeg P u (some (.linear C n j h none)) with hneg
  have hcan : ∀ {t : Sig.GTerm}, T.normTerm t = t → Canon P.top t := fun {t} ht => by
    have := canon_c_to_r (rtheory P E rules hL) D hd (canon_norm (destrTop_topCanon _ D hc hd) t)
    rwa [show norm (destrTop (rtheory P E rules hL) D) t = t from ht] at this
  obtain ⟨-, -, -, hMl, hNl⟩ := hL.symbols op _ hop
  change MergeLaws M E op u (layer P) (GroupAtom P.top op i u) at hMl
  have hm : ∀ a b, P.top op [a, b] = M.gmul neg op i u a b := top_groupM hop
  have hiv : ∀ a, P.top i [a] = M.ginv neg op i u a := top_inverseM hinv hop
  have hcg : ∀ {t : Sig.GTerm}, T.normTerm t = t → _ := fun {t} ht =>
    canon_gflatM M neg hm hiv hMl hNl t (hcan ht)
  have hr : T.normTerm (.func op [a, b]) = P.top op [a, b] :=
    normTerm_layer hL D hc hd (isOpaque_of_lookup hop) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb)
  have hrn : T.normTerm (P.top op [a, b]) = P.top op [a, b] := by
    rw [← hr]; exact T.normTerm_idempotent _
  have hA := (hcg ha).1
  have hB := (hcg hb).1
  have hEq := equiv_gflat_mulM M neg hm hMl hNl hA hB
  rw [hr]
  rcases x with x | ⟨k, y⟩
  · simp only [coefM, gcoefT_eq]
    split
    · rename_i hx
      have hxk : M.key x = none := by rw [hMdef, linear_key]; simpa using hx
      simp only [coef]
      rw [hEq.1 x hxk, gcoef_gadd]
    · simp
  · rw [coefM_inr, coefM_inr, coefM_inr]
    -- the atom with the key `k` of the product: the merge of the factors'
    have hgood := (hcg hrn).2.2.1
    have hgA := (hcg ha).2.2.1
    have hgB := (hcg hb).2.2.1
    have hat : ∀ {t : Sig.GTerm}, MGood M (gflat op i u t) →
        atomAt op i u C n j k t = encAt M k (gflat op i u t).1 := fun hg => by
      unfold atomAt
      rw [encAt_eq_find hg.1]
    have hneg0 : negs M neg (gadd (gflat op i u a) (gflat op i u b)) = [] :=
      negs_of_unkeyed M neg fun v hv => by
        simp only [Engine.Theories.DHGroup.gadd, List.mem_append] at hv
        rcases hv with hv | hv
        · exact hgA.2 v hv
        · exact hgB.2 v hv
    have hprod : atomAt op i u C n j k (P.top op [a, b]) =
        oplus M (atomAt op i u C n j k a) (atomAt op i u C n j k b) := by
      rw [hat hgood, hat hgA, hat hgB]
      have h2 := hEq.2 k
      rw [negs_of_unkeyed M neg hgood.2, List.append_nil, hneg0, List.append_nil] at h2
      rw [h2]
      exact encAt_append hMl k (fun v hv => hA v (.inl hv)) (fun v hv => hB v (.inl hv))
    rw [hprod]
    -- the values add by `h`
    have hinfo : ∀ {t w : Sig.GTerm}, T.normTerm t = t → atomAt op i u C n j k t = some w →
        gSplit C n j w = some (k, valOf C n j w) ∧ k.length + 1 = n := by
      intro t w ht hw
      have hk : keyOf C n j w = some k := by simpa using List.find?_some hw
      unfold keyOf at hk
      obtain ⟨⟨k', v⟩, hs, hk'⟩ := Option.map_eq_some_iff.mp hk
      simp only at hk'
      subst hk'
      have hv : valOf C n j w = v := by simp [valOf, hs]
      rw [hv]
      exact ⟨hs, (gSplit_some hs).2⟩
    have hCu : C ≠ u := fun hCu => by rw [hCu, hu] at hC; cases hC
    cases h1 : atomAt op i u C n j k a with
    | none => simp [oplus, valCoef]
    | some w1 =>
      cases h2 : atomAt op i u C n j k b with
      | none => simp [oplus, valCoef]
      | some w2 =>
        obtain ⟨hs1, hl⟩ := hinfo ha h1
        obtain ⟨hs2, -⟩ := hinfo hb h2
        have hls1 : linSplit C n j none w1 = some (k, valOf C n j w1) := by simp [linSplit, hs1]
        have hls2 : linSplit C n j none w2 = some (k, valOf C n j w2) := by simp [linSplit, hs2]
        simp only [oplus]
        rw [hMdef, linear_combine hls1 hls2]
        have hbh : P.baseTop h [valOf C n j w1, valOf C n j w2] =
            gmul h hi e (valOf C n j w1) (valOf C n j w2) := by
          rw [baseTop_of_lookup hh]; rfl
        rw [hbh]
        generalize hs : gmul h hi e (valOf C n j w1) (valOf C n j w2) = s
        have hcs : ∀ y, coef h hi e y s = coef h hi e y (valOf C n j w1) +
            coef h hi e y (valOf C n j w2) := fun y => by rw [← hs, coef_gmul]
        unfold linBuild
        simp only [baseTop_unitRule hC hj hl s]
        by_cases hse : s = .func e []
        · have := hcs y
          rw [hse, coef_one] at this
          simp [hse, valCoef, this]
        · have hne : (GTerm.func C (argPut j s k) : Sig.GTerm) ≠ .func u [] :=
            fun h' => hCu (GTerm.func.inj h').1
          have hval : valOf C n j (.func C (argPut j s k)) = s := by
            simp [valOf, gSplit_func hj hl]
          simp [hse, hne, valCoef, hval, hcs]

include hL hd hop hinv hu hC hh hhi hj in
/-- **The carrier of a model over a table with a group entry whose merge is linear is a carrier
with the merged group**, with any layer of the model's equations on it. -/
theorem mergedCarrier_withDestructors :
    Group.MergedCarrier (GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules hL) D hc hd))
      op i u C n j h hi e := by
  set T := GTheory.ofRTheory (RTheory.withDestructors (rtheory P E rules hL) D hc hd) with hT
  set M := Merge.linear P.baseTop u C n j h none with hMdef
  set neg := groupNeg P u (some (.linear C n j h none)) with hneg
  have hcan : ∀ {t : Sig.GTerm}, T.normTerm t = t → Canon P.top t := fun {t} ht => by
    have := canon_c_to_r (rtheory P E rules hL) D hd (canon_norm (destrTop_topCanon _ D hc hd) t)
    rwa [show norm (destrTop (rtheory P E rules hL) D) t = t from ht] at this
  obtain ⟨-, -, ⟨hgeq, -⟩, hMl, hNl⟩ := hL.symbols op _ hop
  change MergeLaws M E op u (layer P) (GroupAtom P.top op i u) at hMl
  have hm : ∀ a b, P.top op [a, b] = M.gmul neg op i u a b := top_groupM hop
  have hiv : ∀ a, P.top i [a] = M.ginv neg op i u a := top_inverseM hinv hop
  have hcg : ∀ {t : Sig.GTerm}, T.normTerm t = t → _ := fun {t} ht =>
    canon_gflatM M neg hm hiv hMl hNl t (hcan ht)
  have hCu : C ≠ u := fun hCu => by rw [hCu, hu] at hC; cases hC
  have hone : T.normTerm (.func u []) = .func u [] := by
    change norm (destrTop (rtheory P E rules hL) D) (.func u []) = _
    rw [norm_func, destrTop_of_none _ D (ruleFor_of_inTheory _ D hd (isOpaque_of_lookup hu))]
    exact top_kept hu []
  have hCtop : ∀ {args : List Sig.GTerm}, (∀ a ∈ args, T.normTerm a = a) → args.length = n →
      T.normTerm (.func C args) =
        if args[j]? = some (.func e []) then .func u [] else .func C args := fun hargs hl => by
    rw [normTerm_layer hL D hc hd (isOpaque_of_lookup hC) hargs, top_eq_baseTop_root hC]
    exact baseTop_C hC hj hl
  have hmul := fun {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) =>
    coefM_mul hL D hc hd hop hinv hu hC hh hhi hj (e := e) ha hb
  refine
    { one := hone
      canon := fun ht => ⟨(hcg ht).2.1, (hcg ht).2.2.2⟩
      denom := fun ht v hv => by
        rw [← linear_key (base := P.baseTop) (u := u) (h := h)]
        exact (hcg ht).2.2.1.2 v hv
      oneKey := fun ht k => filter_key_le_one (hcg ht).2.2.1.1 k
      keyed := fun {t} ht w hw k hk => ?_
      coef_mul := hmul
      coef_inv := fun {a} ha x => ?_
      app := fun args hl hargs hne => by rw [hCtop hargs hl, ite_eq_right hne]
      unit := fun args hl hargs hf => by rw [hCtop hargs hl, ite_eq_left hf]
      sub := fun f args ht a ha => ?_ }
  · -- an atom with a key: `C` at a value normal for `h`, other than `e`
    have hwC : Canon P.top w := ((hcg ht).1 w (.inl hw)).1
    unfold keyOf at hk
    obtain ⟨⟨k', v⟩, hs, hk'⟩ := Option.map_eq_some_iff.mp hk
    simp only at hk'
    subst hk'
    have hv : valOf C n j w = v := by simp [valOf, hs]
    rw [hv]
    obtain ⟨hw', hl⟩ := gSplit_some hs
    have hvC : Canon P.top v := canon_args (hw' ▸ hwC) v (mem_argPut.mpr (Or.inl rfl))
    have H := canon_gflat (nm := P.top) (top_group hh) (top_inverse hhi hh) v hvC
    refine ⟨⟨H.2.1, H.2.2⟩, fun hve => ?_⟩
    have hfix := (canon_func.mp (hw' ▸ hwC)).2
    rw [top_eq_baseTop_root hC, baseTop_unitRule hC hj hl, ite_eq_left hve] at hfix
    exact hCu (GTerm.func.inj hfix).1.symm
  · -- the inverse: from `op(x, i(x)) = u`, which the normalizer respects
    have hr := T.normTerm_idempotent (.func i [a])
    have hlaw : T.normTerm (.func op [a, T.normTerm (.func i [a])]) = .func u [] := by
      have hia : T.normTerm (.func i [a]) = P.top i [a] :=
        normTerm_layer hL D hc hd (isOpaque_of_lookup hinv) (by simpa using ha)
      rw [normTerm_layer hL D hc hd (isOpaque_of_lookup hop) (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hr), hia]
      have heq := norm_eq_of_eq (cert hL) (EquationalEq.equation
        (hgeq (.func op [GTermPattern.x, .func i [GTermPattern.x]], .func u [])
          (by simp [SymbolNorm.groupEquations])) (fun _ => a))
      change norm P.top (.func op [a, .func i [a]]) = norm P.top (.func u []) at heq
      simp only [norm_func, List.map_cons, List.map_nil, canon_norm_eq (hcan ha), top_kept hu]
        at heq
      exact heq
    have h0 := hmul ha hr x
    rw [hlaw] at h0
    have hz : coefM op i u C n j h hi e x (.func u []) = 0 := by
      rcases x with x | ⟨k, y⟩
      · simp [coefM, gcoefT, gflat]
      · simp [coefM, atomAt, gflat]
    omega
  · -- the arguments of a normal form are normal
    have hcn := canon_norm (destrTop_topCanon (rtheory P E rules hL) D hc hd) (.func f args)
    rw [show norm (destrTop (rtheory P E rules hL) D) (.func f args) = .func f args from ht] at hcn
    exact canon_norm_eq (canon_args hcn a ha)

end Model

end Tamalean.Metatheory.Theories.SymbolNormalizer
