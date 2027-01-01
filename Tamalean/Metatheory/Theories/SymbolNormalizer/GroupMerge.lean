module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Sum

/-!
# An abelian group with a merge

`Merge.gmul M neg` is an abelian group's product whose atoms with a key are positive, one per key:
an inverse atom with a key is negated by `neg`, and the atoms of one key merged by `M`.  Its laws,
for a merge with its laws on canonical group atoms (`MergeLaws`) and a negation with its own
(`NegLaws`: it equals the inverse, and an atom and its negation cancel):

* normal forms are the Lankford normal forms of the bags without an inverse atom with a key or two
  atoms of one key (`MGood`), so products and inverses of normal forms are normal
  (`canon_mulM`, `canon_invM`) and AC-normal (`acCanon_mulM`);
* the product and the inverse rewrite by the equations only (`eq_gmulM`, `eq_ginvM`);
* AC and the group's axioms have one normal form on both sides (`mulM_comm`, `mulM_assoc`,
  `mulM_unit`, `mulM_inv`), since two good bags with the same coefficients at the atoms without a
  key and the same merge per key have one normal form (`gNF_equiv`);
* neither brings in a layer atom (`layerAtoms_gmulM`, `layerAtoms_ginvM`).

Without keys, it is the group's product (`gmul_noKeys`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Theories.DHGroup Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (encode)

variable {TSig : GTermSignature} (M : Merge TSig) (neg : GTerm TSig → Option (GTerm TSig))

/-- **What a merge at a group needs of its negation** `neg`, for the equations `E`, the group
`mult`, `inv`, `one`, the layer `inT` and the atoms `Q` it is used on: the negation equals the
inverse; an atom of `Q` with a key has a negation of `Q` with that key, which cancels it; and it
brings in no layer atom. -/
structure NegLaws (E : Equations TSig) (mult inv one : TSig.FunSym) (inT : TSig.FunSym → Bool)
    (Q : GTerm TSig → Prop) : Prop where
  equal : ∀ g, (M.key g).isSome → EquationalEq E (.func inv [g]) ((neg g).getD (.func one []))
  cancel : ∀ g, Q g → (M.key g).isSome →
    ∃ h, neg g = some h ∧ Q h ∧ M.key h = M.key g ∧ M.combine g h = none
  layer : ∀ g h, neg g = some h → ∀ v ∈ layerAtoms inT h, v ∈ layerAtoms inT g

/-- Without keys, nothing is negated. -/
theorem negLaws_noKeys {E : Equations TSig} {mult inv one : TSig.FunSym}
    {inT : TSig.FunSym → Bool} {Q : GTerm TSig → Prop} :
    NegLaws (noKeys (TSig := TSig)) (fun _ => none) E mult inv one inT Q where
  equal _ h := by simp [noKeys] at h
  cancel _ _ h := by simp [noKeys] at h
  layer _ _ h := by cases h

/-! ## Good bags -/

/-- The negations of the denominator's atoms with a key. -/
def negs (X : SBag TSig) : List (GTerm TSig) :=
  (X.2.filter fun v => (M.key v).isSome).filterMap neg

theorem gpre_def (X : SBag TSig) :
    M.gpre neg X = ((X.1 ++ negs M neg X).foldr M.ins [], X.2.filter fun v => (M.key v).isNone) :=
  rfl

/-- **A good bag**: no atom with a key in the denominator, no two atoms of one key in the
numerator. -/
def MGood (X : SBag TSig) : Prop := NoMerge M X.1 ∧ ∀ v ∈ X.2, M.key v = none

theorem noMerge_of_unkeyed {L : List (GTerm TSig)} (h : ∀ v ∈ L, M.key v = none) :
    NoMerge M L := by
  induction L with
  | nil => exact .nil
  | cons a L ih =>
      refine List.pairwise_cons.mpr ⟨fun b _ ⟨k, ha, _⟩ => ?_, ih fun v hv => h v (by simp [hv])⟩
      rw [h a (by simp)] at ha
      cases ha

theorem subClosed_mGood : SubClosed (MGood M) := by
  rintro X Y ⟨hn, hq⟩ ⟨l₁, hp₁, hs₁⟩ ⟨l₂, hp₂, hs₂⟩
  exact ⟨noMerge_perm hp₁ (List.Pairwise.sublist hs₁ hn),
    fun v hv => hq v (hs₂.subset (hp₂.mem_iff.mpr hv))⟩

theorem mGood_single (t : GTerm TSig) : MGood M ([t], []) :=
  ⟨List.pairwise_singleton _ _, by simp⟩

theorem mGood_of_nil {Q : List (GTerm TSig)} (h : MGood M ([], Q)) : MGood M (Q, []) :=
  ⟨noMerge_of_unkeyed M h.2, by simp⟩

theorem mGood_nil : MGood M (([], []) : SBag TSig) := ⟨.nil, by simp⟩

theorem negs_of_unkeyed {X : SBag TSig} (h : ∀ v ∈ X.2, M.key v = none) : negs M neg X = [] := by
  simp only [negs]
  rw [List.filter_eq_nil_iff.mpr fun v hv => by simp [h v hv]]
  rfl

/-- On a good bag, merging changes nothing but the order. -/
theorem gpre_of_good {X : SBag TSig} (hX : MGood M X) :
    (M.gpre neg X).1.Perm X.1 ∧ (M.gpre neg X).2 = X.2 := by
  refine ⟨?_, ?_⟩
  · rw [gpre_def, negs_of_unkeyed M neg hX.2, List.append_nil]
    exact foldr_ins_perm hX.1
  · exact List.filter_eq_self.mpr fun v hv => by simp [hX.2 v hv]

theorem gNF_perm {mult inv one : TSig.FunSym} {X Y : SBag TSig} (h₁ : X.1.Perm Y.1)
    (h₂ : X.2.Perm Y.2) : gNF mult inv one X = gNF mult inv one Y :=
  gNF_congr fun x => by simp only [gcoef, h₁.count_eq, h₂.count_eq]

theorem gNF_gpre_of_good {mult inv one : TSig.FunSym} {X : SBag TSig} (hX : MGood M X) :
    gNF mult inv one (M.gpre neg X) = gNF mult inv one X := by
  obtain ⟨h₁, h₂⟩ := gpre_of_good M neg hX
  exact gNF_perm h₁ (h₂ ▸ .refl _)

variable {mult inv one : TSig.FunSym}

theorem gmulM_of_good {a b : GTerm TSig}
    (h : MGood M (gadd (gflat mult inv one a) (gflat mult inv one b))) :
    M.gmul neg mult inv one a b = gmul mult inv one a b :=
  gNF_gpre_of_good M neg h

theorem ginvM_of_good {a : GTerm TSig} (h : MGood M (gflat mult inv one a).swap) :
    M.ginv neg mult inv one a = ginv mult inv one a :=
  gNF_gpre_of_good M neg h

/-- **Without keys, the group's product.** -/
theorem gmul_noKeys (a b : GTerm TSig) :
    (noKeys (TSig := TSig)).gmul (fun _ => none) mult inv one a b = gmul mult inv one a b :=
  gmulM_of_good _ _ ⟨noMerge_of_unkeyed _ fun _ _ => rfl, fun _ _ => rfl⟩

theorem ginv_noKeys (a : GTerm TSig) :
    (noKeys (TSig := TSig)).ginv (fun _ => none) mult inv one a = ginv mult inv one a :=
  ginvM_of_good _ _ ⟨noMerge_of_unkeyed _ fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## With the laws -/

section Laws

variable {E : Equations TSig} {inT : TSig.FunSym → Bool} {Q : GTerm TSig → Prop}
  (hM : MergeLaws M E mult one inT Q) (hN : NegLaws M neg E mult inv one inT Q)

include hN in
theorem negs_Q {X : SBag TSig} (hX : ∀ v ∈ X.2, Q v) :
    ∀ v ∈ negs M neg X, Q v ∧ (M.key v).isSome := by
  intro v hv
  obtain ⟨g, hg, hgv⟩ := List.mem_filterMap.mp hv
  obtain ⟨hgX, hgk⟩ := List.mem_filter.mp hg
  obtain ⟨h, hh, hQ, hk, -⟩ := hN.cancel g (hX g hgX) hgk
  rw [hh] at hgv
  cases hgv
  exact ⟨hQ, by rw [hk]; exact hgk⟩

include hN in
theorem numer_Q {X : SBag TSig} (hX : ∀ v, InBag v X → Q v) :
    ∀ v ∈ X.1 ++ negs M neg X, Q v :=
  List.forall_mem_append.mpr ⟨fun v hv => hX v (.inl hv),
    fun v hv => (negs_Q M neg hN (fun w hw => hX w (.inr hw)) v hv).1⟩

include hM hN in
/-- Merging keeps the atoms of `Q`. -/
theorem gpre_Q {X : SBag TSig} (hX : ∀ v, InBag v X → Q v) :
    ∀ v, InBag v (M.gpre neg X) → Q v := by
  intro v hv
  rcases hv with hv | hv
  · exact forall_foldr_ins_Q hM (fun _ h => by cases h) (numer_Q M neg hN hX) v hv
  · exact hX v (.inr (List.mem_filter.mp hv).1)

include hM hN in
/-- **Merging makes a bag good.** -/
theorem gpre_good {X : SBag TSig} (hX : ∀ v, InBag v X → Q v) : MGood M (M.gpre neg X) :=
  ⟨noMerge_foldr hM (fun _ h => by cases h) .nil (numer_Q M neg hN hX),
    fun v hv => by simpa using (List.mem_filter.mp hv).2⟩

/-! ### The same normal form -/

/-- **Two bags add up to the same**: the same coefficient at each atom without a key, and per key
the same merge of the numerator's atoms and the denominator's negated. -/
def MEquiv (X Y : SBag TSig) : Prop :=
  (∀ x, M.key x = none → gcoef x X = gcoef x Y) ∧
    ∀ k, encAt M k (X.1 ++ negs M neg X) = encAt M k (Y.1 ++ negs M neg Y)

theorem MEquiv.refl (X : SBag TSig) : MEquiv M neg X X := ⟨fun _ _ => rfl, fun _ => rfl⟩

variable {M neg} in
theorem MEquiv.symm {X Y : SBag TSig} (h : MEquiv M neg X Y) : MEquiv M neg Y X :=
  ⟨fun x hx => (h.1 x hx).symm, fun k => (h.2 k).symm⟩

variable {M neg} in
theorem MEquiv.trans {X Y Z : SBag TSig} (h₁ : MEquiv M neg X Y) (h₂ : MEquiv M neg Y Z) :
    MEquiv M neg X Z :=
  ⟨fun x hx => (h₁.1 x hx).trans (h₂.1 x hx), fun k => (h₁.2 k).trans (h₂.2 k)⟩

/-- **Two good bags that add up to the same have one normal form.** -/
theorem gNF_equiv {X Y : SBag TSig} (hX : MGood M X) (hY : MGood M Y) (h : MEquiv M neg X Y) :
    gNF mult inv one X = gNF mult inv one Y := by
  refine gNF_congr fun x => ?_
  cases hk : M.key x with
  | none => exact h.1 x hk
  | some k =>
      have hX2 : List.count x X.2 = 0 :=
        List.count_eq_zero.mpr fun hx => by rw [hX.2 x hx] at hk; cases hk
      have hY2 : List.count x Y.2 = 0 :=
        List.count_eq_zero.mpr fun hx => by rw [hY.2 x hx] at hk; cases hk
      have he := h.2 k
      rw [negs_of_unkeyed M neg hX.2, negs_of_unkeyed M neg hY.2, List.append_nil,
        List.append_nil] at he
      simp only [gcoef, hX2, hY2, count_keyed hk hX.1, count_keyed hk hY.1, he]

include hM in
/-- In lists without two atoms of one key, the merge under a key is read off the counts of the
atoms with that key. -/
theorem encAt_eq_of_count {k : List (GTerm TSig)} {L L' : List (GTerm TSig)} (hn : NoMerge M L)
    (hn' : NoMerge M L') (hQ : ∀ v ∈ L, Q v) (hQ' : ∀ v ∈ L', Q v)
    (h : ∀ v, M.key v = some k → L.count v = L'.count v) : encAt M k L = encAt M k L' := by
  have key : ∀ {L L' : List (GTerm TSig)}, NoMerge M L → NoMerge M L' → (∀ v ∈ L, Q v) →
      (∀ v, M.key v = some k → L.count v = L'.count v) →
      ∀ w, encAt M k L = some w → encAt M k L' = some w := by
    intro L L' hn hn' hQ h w hw
    have hk := (keyVal_encAt hM k hQ w hw).1
    have h1 := count_keyed hk hn
    have h2 := count_keyed hk hn'
    rw [hw, ite_eq_left rfl] at h1
    rw [← h w hk, h1] at h2
    by_contra hne
    rw [ite_eq_right hne] at h2
    cases h2
  cases hL : encAt M k L with
  | some w => exact (key hn hn' hQ h w hL).symm
  | none =>
      cases hL' : encAt M k L' with
      | none => rfl
      | some w =>
          have := key hn' hn hQ' (fun v hv => (h v hv).symm) w hL'
          rw [hL] at this
          cases this

include hM hN in
/-- Merging adds up to the same. -/
theorem equiv_gpre {X : SBag TSig} (hX : ∀ v, InBag v X → Q v) :
    MEquiv M neg (M.gpre neg X) X := by
  have hL := numer_Q M neg hN hX
  have hD := denEq_foldr hM (R := []) (fun _ h => by cases h) hL
  rw [List.nil_append] at hD
  refine ⟨fun x hx => ?_, fun k => ?_⟩
  · have hp : (fun v => (M.key v).isNone) x = true := by simp [hx]
    have hc := hD.1.count_eq x
    simp only [aliens] at hc
    rw [List.count_filter (p := fun v => (M.key v).isNone) hp,
      List.count_filter (p := fun v => (M.key v).isNone) hp] at hc
    have hn : List.count x (negs M neg X) = 0 := List.count_eq_zero.mpr fun hxn => by
      have := (negs_Q M neg hN (fun w hw => hX w (.inr hw)) x hxn).2
      rw [hx] at this
      cases this
    simp only [gcoef, gpre_def]
    rw [List.count_filter (p := fun v => (M.key v).isNone) hp, hc, List.count_append, hn]
    omega
  · rw [negs_of_unkeyed M neg (gpre_good M neg hM hN hX).2, List.append_nil]
    exact hD.2 k

include hM in
/-- The canonical pair of a good bag adds up to the same. -/
theorem equiv_nfPair {X : SBag TSig} (hX : MGood M X) (hXQ : ∀ v, InBag v X → Q v) :
    MEquiv M neg (nfPair X) X := by
  have hgood := (subClosed_mGood M).nfPair hX
  refine ⟨fun x _ => gcoef_nfPair x X, fun k => ?_⟩
  rw [negs_of_unkeyed M neg hgood.2, negs_of_unkeyed M neg hX.2, List.append_nil, List.append_nil]
  refine encAt_eq_of_count M hM hgood.1 hX.1 (fun v hv => hXQ v (mem_nfPair (.inl hv)))
    (fun v hv => hXQ v (.inl hv)) fun v hv => ?_
  have h2 : List.count v X.2 = 0 :=
    List.count_eq_zero.mpr fun hx => by rw [hX.2 v hx] at hv; cases hv
  have := (count_nfPair v X).1
  omega

include hM hN in
/-- Bags that add up to the same add up to the same with a third. -/
theorem equiv_gadd {X X' Y Y' : SBag TSig} (hX : ∀ v, InBag v X → Q v)
    (hX' : ∀ v, InBag v X' → Q v) (hY : ∀ v, InBag v Y → Q v) (hY' : ∀ v, InBag v Y' → Q v)
    (h₁ : MEquiv M neg X X') (h₂ : MEquiv M neg Y Y') :
    MEquiv M neg (gadd X Y) (gadd X' Y') := by
  refine ⟨fun x hx => by rw [gcoef_gadd, gcoef_gadd, h₁.1 x hx, h₂.1 x hx], fun k => ?_⟩
  have hneg : ∀ X Y : SBag TSig, negs M neg (gadd X Y) = negs M neg X ++ negs M neg Y := by
    intro X Y
    simp [negs, Engine.Theories.DHGroup.gadd, List.filter_append, List.filterMap_append]
  have hp : ∀ X Y : SBag TSig, ((gadd X Y).1 ++ negs M neg (gadd X Y)).Perm
      ((X.1 ++ negs M neg X) ++ (Y.1 ++ negs M neg Y)) := by
    intro X Y
    rw [hneg]
    exact List.perm_iff_count.mpr fun a => by
      simp only [Engine.Theories.DHGroup.gadd, List.count_append]; omega
  have hq : ∀ X Y : SBag TSig, (∀ v, InBag v X → Q v) → (∀ v, InBag v Y → Q v) →
      ∀ v ∈ (gadd X Y).1 ++ negs M neg (gadd X Y), Q v := fun X Y hX hY =>
    numer_Q M neg hN fun v hv => (inBag_gadd hv).elim (hX v) (hY v)
  rw [encAt_perm hM k (hp X Y) (hq X Y hX hY), encAt_perm hM k (hp X' Y') (hq X' Y' hX' hY'),
    encAt_append hM k (numer_Q M neg hN hX) (numer_Q M neg hN hY),
    encAt_append hM k (numer_Q M neg hN hX') (numer_Q M neg hN hY'), h₁.2 k, h₂.2 k]

include hM hN in
/-- Bags equal up to order add up to the same. -/
theorem equiv_of_perm {X Y : SBag TSig} (hX : ∀ v, InBag v X → Q v) (h₁ : X.1.Perm Y.1)
    (h₂ : X.2.Perm Y.2) : MEquiv M neg X Y := by
  refine ⟨fun x _ => by simp only [gcoef, h₁.count_eq, h₂.count_eq], fun k => ?_⟩
  exact encAt_perm hM k (h₁.append ((h₂.filter _).filterMap _)) (numer_Q M neg hN hX)

include hM hN in
/-- **An atom with a key and its negation cancel**: a list of them adds up to nothing. -/
theorem encAt_cancel (k : List (GTerm TSig)) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v ∧ (M.key v).isSome) →
      encAt M k (L ++ L.filterMap neg) = none
  | [], _ => rfl
  | g :: L, hL => by
      have hg := hL g (by simp)
      have hL' : ∀ v ∈ L, Q v ∧ (M.key v).isSome := fun v hv => hL v (by simp [hv])
      obtain ⟨h, hh, hhQ, hk, hc⟩ := hN.cancel g hg.1 hg.2
      have hLQ : ∀ v ∈ L ++ L.filterMap neg, Q v := by
        refine List.forall_mem_append.mpr ⟨fun v hv => (hL' v hv).1, fun v hv => ?_⟩
        obtain ⟨g', hg', hv'⟩ := List.mem_filterMap.mp hv
        obtain ⟨h', hh', hQ', -⟩ := hN.cancel g' (hL' g' hg').1 (hL' g' hg').2
        rw [hh'] at hv'
        cases hv'
        exact hQ'
      have hp : ((g :: L) ++ (g :: L).filterMap neg).Perm (g :: h :: (L ++ L.filterMap neg)) := by
        rw [List.filterMap_cons, hh, List.cons_append]
        exact List.Perm.cons g List.perm_middle
      have hQall : ∀ v ∈ (g :: L) ++ (g :: L).filterMap neg, Q v := fun v hv => by
        rcases List.mem_cons.mp (hp.mem_iff.mp hv) with rfl | hv
        · exact hg.1
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact hhQ
          · exact hLQ v hv
      rw [encAt_perm hM k hp hQall, encAt_cons, encAt_cons, encAt_cancel k hL',
        oplus_none_right]
      unfold valAt
      by_cases hgk : M.key g = some k
      · rw [ite_eq_left hgk, ite_eq_left (hk.trans hgk)]
        exact hc
      · rw [ite_eq_right hgk, ite_eq_right (by rw [hk]; exact hgk)]
        rfl

/-! ### Equal modulo the equations -/

/-- In a group, a term equal to its own square is the unit. -/
theorem eq_unit_of_idem (hG : HasGroup E mult inv one) {b : GTerm TSig}
    (h : EquationalEq E b (.func mult [b, b])) : EquationalEq E b (.func one []) := by
  -- `b = b·(b·b⁻¹) = (b·b)·b⁻¹ = b·b⁻¹ = 1`
  refine (ACU.eq_unit hG.acu b).symm.trans ?_
  refine (ACU.congr2 mult (.refl b) (hG.inv_right b).symm).trans ?_
  refine (ACU.eq_assoc hG.acu _ _ _).trans ?_
  exact (ACU.congr2 mult h.symm (.refl _)).trans (hG.inv_right b)

/-- In a group, `a·b = 1` makes `b` the inverse of `a`. -/
theorem eq_inv_of_mul (hG : HasGroup E mult inv one) {a b : GTerm TSig}
    (h : EquationalEq E (.func mult [a, b]) (.func one [])) :
    EquationalEq E (.func inv [a]) b := by
  -- `a⁻¹ = a⁻¹·(a·b) = (a⁻¹·a)·b = b`
  refine (ACU.eq_unit hG.acu _).symm.trans ?_
  refine (ACU.congr2 mult (.refl _) h.symm).trans ?_
  refine (ACU.eq_assoc hG.acu _ _ _).trans ?_
  refine (ACU.congr2 mult ((ACU.eq_comm hG.acu _ _).trans (hG.inv_right a)) (.refl _)).trans ?_
  exact ACU.eq_unit_left hG.acu b

include hN in
/-- The inverse of the comb of atoms with a key is the comb of their negations. -/
theorem eq_inv_encode (hG : HasGroup E mult inv one) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, (M.key v).isSome) →
      EquationalEq E (.func inv [encode mult one L]) (encode mult one (L.filterMap neg))
  | [], _ => hG.inv_one
  | g :: L, hL => by
      have ih := eq_inv_encode hG (L := L) fun v hv => hL v (by simp [hv])
      refine (congr1 inv (ACU.eq_encode_cons hG.acu g L)).trans ?_
      refine (hG.inv_mult g _).symm.trans ?_
      refine (ACU.congr2 mult (hN.equal g (hL g (by simp))) ih).trans ?_
      rw [List.filterMap_cons]
      cases neg g with
      | none => exact ACU.eq_unit_left hG.acu _
      | some h => exact (ACU.eq_encode_cons hG.acu h _).symm

include hM hN in
/-- **Merging is derivable.** -/
theorem eq_senc_gpre (hG : HasGroup E mult inv one) (X : SBag TSig) :
    EquationalEq E (senc mult inv one X) (senc mult inv one (M.gpre neg X)) := by
  set K := X.2.filter fun v => (M.key v).isSome
  set U := X.2.filter fun v => (M.key v).isNone
  have hKU : (K ++ U).Perm X.2 := by
    have := List.filter_append_perm (fun v => (M.key v).isSome) X.2
    simpa [K, U, Option.not_isSome] using this
  have hK : ∀ v ∈ K, (M.key v).isSome := fun v hv => (List.mem_filter.mp hv).2
  show EquationalEq E (.func mult [encode mult one X.1, .func inv [encode mult one X.2]])
    (.func mult [encode mult one ((X.1 ++ negs M neg X).foldr M.ins []), .func inv [encode mult one U]])
  -- `inv` of the denominator: the negations times the inverse of the rest
  have hinv : EquationalEq E (.func inv [encode mult one X.2])
      (.func mult [encode mult one (negs M neg X), .func inv [encode mult one U]]) := by
    refine (congr1 inv (ACU.eq_encode_perm hG.acu hKU.symm)).trans ?_
    refine (congr1 inv (ACU.eq_encode_append hG.acu K U).symm).trans ?_
    refine (hG.inv_mult _ _).symm.trans ?_
    exact ACU.congr2 mult (eq_inv_encode M neg hN hG hK) (.refl _)
  refine (ACU.congr2 mult (.refl _) hinv).trans ?_
  refine (ACU.eq_assoc hG.acu _ _ _).trans ?_
  refine ACU.congr2 mult ((ACU.eq_encode_append hG.acu _ _).trans ?_) (.refl _)
  have := eq_foldr_ins hG.acu hM [] (X.1 ++ negs M neg X)
  rwa [List.nil_append] at this

include hM hN in
/-- **A `mult` node equals the product with a merge.** -/
theorem eq_gmulM (hG : HasGroup E mult inv one) (a b : GTerm TSig) :
    EquationalEq E (.func mult [a, b]) (M.gmul neg mult inv one a b) := by
  have h := eq_senc_gflat hG (.func mult [a, b])
  rw [gflat_mult] at h
  exact (h.trans (eq_senc_gpre M neg hM hN hG _)).trans (eq_senc_gNF hG _)

include hM hN in
/-- **An `inv` node equals the inverse with a merge.** -/
theorem eq_ginvM (hG : HasGroup E mult inv one) (a : GTerm TSig) :
    EquationalEq E (.func inv [a]) (M.ginv neg mult inv one a) := by
  have h := eq_senc_gflat hG (.func inv [a])
  rw [gflat_inv] at h
  exact (h.trans (eq_senc_gpre M neg hM hN hG _)).trans (eq_senc_gNF hG _)

/-! ### Local -/

section Atoms

variable (hmT : inT mult = true) (hiT : inT inv = true) (hoT : inT one = true)

include hM hN in
theorem layerAtoms_gpre {X : SBag TSig} {w u : GTerm TSig} (hw : InBag w (M.gpre neg X))
    (hu : u ∈ layerAtoms inT w) : ∃ v, InBag v X ∧ u ∈ layerAtoms inT v := by
  rcases hw with hw | hw
  · rcases layerAtoms_foldr hM [] hw hu with ⟨x, hx, -⟩ | ⟨x, hx, hux⟩
    · cases hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact ⟨x, .inl hx, hux⟩
      · obtain ⟨g, hg, hgx⟩ := List.mem_filterMap.mp hx
        exact ⟨g, .inr (List.mem_filter.mp hg).1, hN.layer g x hgx u hux⟩
  · exact ⟨w, .inr (List.mem_filter.mp hw).1, hu⟩

include hM hN hmT hiT hoT in
/-- The product with a merge never brings in an atom. -/
theorem layerAtoms_gmulM {a b u : GTerm TSig}
    (h : u ∈ layerAtoms inT (M.gmul neg mult inv one a b)) :
    u ∈ layerAtoms inT a ∨ u ∈ layerAtoms inT b := by
  obtain ⟨v, hv, hu⟩ := layerAtoms_gNF hmT hiT hoT _ u h
  obtain ⟨w, hw, hu'⟩ := layerAtoms_gpre M neg hM hN hv hu
  rcases inBag_gadd hw with hw | hw
  · exact Or.inl (layerAtoms_of_gflat hmT hiT a w u hw hu')
  · exact Or.inr (layerAtoms_of_gflat hmT hiT b w u hw hu')

include hM hN hmT hiT hoT in
/-- The inverse with a merge never brings in an atom. -/
theorem layerAtoms_ginvM {a u : GTerm TSig} (h : u ∈ layerAtoms inT (M.ginv neg mult inv one a)) :
    u ∈ layerAtoms inT a := by
  obtain ⟨v, hv, hu⟩ := layerAtoms_gNF hmT hiT hoT _ u h
  obtain ⟨w, hw, hu'⟩ := layerAtoms_gpre M neg hM hN hv hu
  exact layerAtoms_of_gflat hmT hiT a w u hw.symm hu'

end Atoms

end Laws

/-! ## Canonical forms -/

section Canonical

variable {nm : NormConstructor TSig} {E : Equations TSig} {inT : TSig.FunSym → Bool}
  (hm : ∀ a b, nm mult [a, b] = M.gmul neg mult inv one a b)
  (hi : ∀ a, nm inv [a] = M.ginv neg mult inv one a) (ho : nm one [] = .func one [])
  (hM : MergeLaws M E mult one inT fun v => Canon nm v ∧ IsGAtom mult inv one v)
  (hN : NegLaws M neg E mult inv one inT fun v => Canon nm v ∧ IsGAtom mult inv one v)

include hm hM hN in
theorem hmulM (a b : GTerm TSig) (ha : CanonBag nm mult inv one (gflat mult inv one a))
    (hb : CanonBag nm mult inv one (gflat mult inv one b)) :
    ∃ Y, nm mult [a, b] = gNF mult inv one Y ∧ CanonBag nm mult inv one Y ∧ MGood M Y :=
  ⟨_, hm a b, gpre_Q M neg hM hN (ha.gadd hb), gpre_good M neg hM hN (ha.gadd hb)⟩

include hi hM hN in
theorem hinvM (a : GTerm TSig) (ha : CanonBag nm mult inv one (gflat mult inv one a)) :
    ∃ Y, nm inv [a] = gNF mult inv one Y ∧ CanonBag nm mult inv one Y ∧ MGood M Y :=
  ⟨_, hi a, gpre_Q M neg hM hN ha.swap, gpre_good M neg hM hN ha.swap⟩

include hm hi hM hN in
/-- **The group invariant**: a canonical term's signed bag holds canonical group atoms, is
reduced and good, and encodes the term. -/
theorem canon_gflatM (t : GTerm TSig) (h : Canon nm t) :
    CanonBag nm mult inv one (gflat mult inv one t) ∧ Reduced (gflat mult inv one t) ∧
      MGood M (gflat mult inv one t) ∧
      genc mult inv one (gflat mult inv one t).1 (gflat mult inv one t).2 = t :=
  canon_gflatG (subClosed_mGood M) (fun a b ha hb _ _ => hmulM M neg hm hM hN a b ha hb)
    (fun a ha _ => hinvM M neg hi hM hN a ha) (mGood_single M) t h

include hm hi ho hM hN in
/-- Products of canonical terms are canonical. -/
theorem canon_mulM {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    Canon nm (nm mult [a, b]) :=
  canon_mulG (subClosed_mGood M) (fun a b h => (hm a b).trans (gmulM_of_good M neg h))
    (fun a h => (hi a).trans (ginvM_of_good M neg h)) (fun _ => mGood_of_nil M) ho
    (fun a b ha hb _ _ => hmulM M neg hm hM hN a b ha hb) (fun a ha _ => hinvM M neg hi hM hN a ha)
    (mGood_single M) ha hb

include hm hi ho hM hN in
/-- Inverses of canonical terms are canonical. -/
theorem canon_invM {a : GTerm TSig} (ha : Canon nm a) : Canon nm (nm inv [a]) :=
  canon_invG (subClosed_mGood M) (fun a b h => (hm a b).trans (gmulM_of_good M neg h))
    (fun a h => (hi a).trans (ginvM_of_good M neg h)) (fun _ => mGood_of_nil M) ho
    (fun a b ha hb _ _ => hmulM M neg hm hM hN a b ha hb) (fun a ha _ => hinvM M neg hi hM hN a ha)
    (mGood_single M) ha

include hm hi hM hN in
/-- Canonical terms are AC-canonical for `mult`. -/
theorem acCanon_mulM (t : GTerm TSig) (h : Canon nm t) : AC.Canon (AC.acSpec₁ mult) t :=
  group_acCanonG (subClosed_mGood M) (fun a b ha hb _ _ => hmulM M neg hm hM hN a b ha hb)
    (fun a ha _ => hinvM M neg hi hM hN a ha) (mGood_single M) t h

/-! ### One normal form for AC and the group's axioms -/

include hm hM hN in
theorem equiv_gflat_mulM {a b : GTerm TSig} (ha : CanonBag nm mult inv one (gflat mult inv one a))
    (hb : CanonBag nm mult inv one (gflat mult inv one b)) :
    MEquiv M neg (gflat mult inv one (nm mult [a, b]))
      (gadd (gflat mult inv one a) (gflat mult inv one b)) := by
  have hQ := gpre_Q M neg hM hN (ha.gadd hb)
  rw [hm, Merge.gmul, gflat_gNF fun v hv => (hQ v hv).2]
  exact (equiv_nfPair M neg hM (gpre_good M neg hM hN (ha.gadd hb)) hQ).trans
    (equiv_gpre M neg hM hN (ha.gadd hb))

include hi hM hN in
theorem equiv_gflat_invM {a : GTerm TSig} (ha : CanonBag nm mult inv one (gflat mult inv one a)) :
    MEquiv M neg (gflat mult inv one (nm inv [a])) (gflat mult inv one a).swap := by
  have hQ := gpre_Q M neg hM hN ha.swap
  rw [hi, Merge.ginv, gflat_gNF fun v hv => (hQ v hv).2]
  exact (equiv_nfPair M neg hM (gpre_good M neg hM hN ha.swap) hQ).trans
    (equiv_gpre M neg hM hN ha.swap)

include hm hi hM hN in
theorem mulM_comm {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    nm mult [a, b] = nm mult [b, a] := by
  have hA := (canon_gflatM M neg hm hi hM hN a ha).1
  have hB := (canon_gflatM M neg hm hi hM hN b hb).1
  rw [hm, hm]
  refine gNF_equiv M neg (gpre_good M neg hM hN (hA.gadd hB)) (gpre_good M neg hM hN (hB.gadd hA))
    ((equiv_gpre M neg hM hN (hA.gadd hB)).trans (MEquiv.trans ?_
      (equiv_gpre M neg hM hN (hB.gadd hA)).symm))
  exact equiv_of_perm M neg hM hN (hA.gadd hB) List.perm_append_comm List.perm_append_comm

include hm hi ho hM hN in
theorem mulM_assoc {a b c : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) (hc : Canon nm c) :
    nm mult [nm mult [a, b], c] = nm mult [a, nm mult [b, c]] := by
  have hA := (canon_gflatM M neg hm hi hM hN a ha).1
  have hB := (canon_gflatM M neg hm hi hM hN b hb).1
  have hC := (canon_gflatM M neg hm hi hM hN c hc).1
  have hAB := (canon_gflatM M neg hm hi hM hN _ (canon_mulM M neg hm hi ho hM hN ha hb)).1
  have hBC := (canon_gflatM M neg hm hi hM hN _ (canon_mulM M neg hm hi ho hM hN hb hc)).1
  rw [hm (nm mult [a, b]) c, hm a (nm mult [b, c])]
  refine gNF_equiv M neg (gpre_good M neg hM hN (hAB.gadd hC)) (gpre_good M neg hM hN (hA.gadd hBC))
    ((equiv_gpre M neg hM hN (hAB.gadd hC)).trans (MEquiv.trans ?_
      (equiv_gpre M neg hM hN (hA.gadd hBC)).symm))
  have h₁ := equiv_gadd M neg hM hN hAB (hA.gadd hB) hC hC
    (equiv_gflat_mulM M neg hm hM hN hA hB) (MEquiv.refl M neg _)
  have h₂ := equiv_gadd M neg hM hN hA hA hBC (hB.gadd hC)
    (MEquiv.refl M neg _) (equiv_gflat_mulM M neg hm hM hN hB hC)
  refine h₁.trans (MEquiv.trans ?_ h₂.symm)
  simp only [Engine.Theories.DHGroup.gadd, List.append_assoc]
  exact MEquiv.refl M neg _

include hm hi ho hM hN in
theorem mulM_swap {a b c : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) (hc : Canon nm c) :
    nm mult [nm mult [a, b], c] = nm mult [nm mult [a, c], b] := by
  rw [mulM_assoc M neg hm hi ho hM hN ha hb hc, mulM_comm M neg hm hi hM hN hb hc,
    ← mulM_assoc M neg hm hi ho hM hN ha hc hb]

include hm hi hM hN in
theorem mulM_unit {a : GTerm TSig} (ha : Canon nm a) : nm mult [a, .func one []] = a := by
  obtain ⟨-, hr, hg, he⟩ := canon_gflatM M neg hm hi hM hN a ha
  have h0 : gadd (gflat mult inv one a) (gflat mult inv one (.func one [] : GTerm TSig)) =
      gflat mult inv one a := by
    rw [gflat_one]; simp [Engine.Theories.DHGroup.gadd]
  rw [hm, Merge.gmul, h0, gNF_gpre_of_good M neg hg, gNF_of_reduced hr, he]

include hm hi hM hN in
theorem mulM_inv {a : GTerm TSig} (ha : Canon nm a) : nm mult [a, nm inv [a]] = .func one [] := by
  obtain ⟨hA, -, hg, -⟩ := canon_gflatM M neg hm hi hM hN a ha
  have hI := (gpre_Q M neg hM hN hA.swap)
  have hIc : CanonBag nm mult inv one (gflat mult inv one (nm inv [a])) := by
    rw [hi, Merge.ginv, gflat_gNF fun v hv => (hI v hv).2]
    exact fun v hv => hI v (mem_nfPair hv)
  rw [hm, Merge.gmul]
  have hzero : gNF mult inv one (([], []) : SBag TSig) = .func one [] := rfl
  rw [← hzero]
  refine gNF_equiv M neg (gpre_good M neg hM hN (hA.gadd hIc)) (mGood_nil M)
    ((equiv_gpre M neg hM hN (hA.gadd hIc)).trans ?_)
  refine (equiv_gadd M neg hM hN hA hA hIc hA.swap (MEquiv.refl M neg _)
    (equiv_gflat_invM M neg hi hM hN hA)).trans ⟨fun x _ => by simp; omega, fun k => ?_⟩
  -- per key: the numerator's atoms with a key and their negations cancel
  set A := gflat mult inv one a
  have hneg : negs M neg (gadd A A.swap) = (A.1.filter fun v => (M.key v).isSome).filterMap neg := by
    have h2 : (A.2.filter fun v => (M.key v).isSome) = [] :=
      List.filter_eq_nil_iff.mpr fun v hv => by simp [hg.2 v hv]
    simp only [negs, Engine.Theories.DHGroup.gadd, Prod.snd_swap, List.filter_append, h2,
      List.nil_append]
  set Kp := A.1.filter fun v => (M.key v).isSome
  have hKA : (Kp ++ A.1.filter fun v => !(M.key v).isSome).Perm A.1 :=
    List.filter_append_perm (fun v => (M.key v).isSome) A.1
  have hp : ((gadd A A.swap).1 ++ negs M neg (gadd A A.swap)).Perm
      ((A.2 ++ A.1.filter fun v => !(M.key v).isSome) ++ (Kp ++ Kp.filterMap neg)) := by
    rw [hneg]
    refine List.perm_iff_count.mpr fun x => ?_
    have hc := hKA.count_eq x
    simp only [Engine.Theories.DHGroup.gadd, Prod.fst_swap, List.count_append] at hc ⊢
    omega
  have hQ1 : ∀ v ∈ (gadd A A.swap).1 ++ negs M neg (gadd A A.swap),
      Canon nm v ∧ IsGAtom mult inv one v :=
    numer_Q M neg hN fun v hv => (inBag_gadd hv).elim (hA v) (hA.swap v)
  have hKp : ∀ v ∈ Kp, (Canon nm v ∧ IsGAtom mult inv one v) ∧ (M.key v).isSome :=
    fun v hv => ⟨hA v (.inl (List.mem_filter.mp hv).1), (List.mem_filter.mp hv).2⟩
  have hU : ∀ v ∈ A.2 ++ A.1.filter fun v => !(M.key v).isSome, valAt M k v = none := by
    intro v hv
    have hk : M.key v = none := by
      rcases List.mem_append.mp hv with hv | hv
      · exact hg.2 v hv
      · simpa using (List.mem_filter.mp hv).2
    simp [valAt, hk]
  rw [encAt_perm hM k hp hQ1, encAt_append hM k (fun v hv => hQ1 v (hp.mem_iff.mpr
      (List.mem_append_left _ hv))) (fun v hv => hQ1 v (hp.mem_iff.mpr (List.mem_append_right _ hv))),
    encAt_of_forall hU, encAt_cancel M neg hM hN k hKp]
  rfl

/-! ### Degrees of the atoms without a key -/

section Degree

variable {q : GTerm TSig → Bool}
  (hq : ∀ v, (Canon nm v ∧ IsGAtom mult inv one v) → (M.key v).isSome → q v = false)
include hq

include hM in
theorem countP_foldr_ins {L : List (GTerm TSig)}
    (hL : ∀ v ∈ L, Canon nm v ∧ IsGAtom mult inv one v) :
    (L.foldr M.ins []).countP q = L.countP q := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      have hR := forall_foldr_ins_Q hM (R := []) (L := L) (fun _ h => by cases h)
        fun v hv => hL v (by simp [hv])
      rw [List.foldr_cons, List.countP_cons, ← ih fun v hv => hL v (by simp [hv])]
      generalize L.foldr M.ins [] = R at hR ⊢
      rcases ins_cases a R with ⟨l₁, g, l₂, rfl, -, ⟨k, hgk, hak⟩, hi⟩ | ⟨-, hi⟩
      · have hgQ := hR g (by simp)
        have hqa := hq a (hL a (by simp)) (by rw [hak]; rfl)
        have hqg := hq g hgQ (by rw [hgk]; rfl)
        have hc : (M.combine g a).toList.countP q = 0 := by
          cases hh : M.combine g a with
          | none => rfl
          | some c =>
              have hk := hM.key_combine g a c k hgQ (hL a (by simp)) hgk hak hh
              simp [hq c (hM.closed g a c hgQ (hL a (by simp)) ⟨k, hgk, hak⟩ hh) (by rw [hk]; rfl)]
        rw [hi]
        simp only [List.countP_append, List.countP_cons, hc, hqa, hqg]
        simp
      · rw [hi, List.countP_append]
        simp

include hM hN in
/-- **Merging keeps the degree of the atoms without a key.** -/
theorem gdeg_gpre {X : SBag TSig} (hX : CanonBag nm mult inv one X) :
    gdeg q (M.gpre neg X) = gdeg q X := by
  have hn : (negs M neg X).countP q = 0 :=
    List.countP_eq_zero.mpr fun v hv => by
      have := negs_Q M neg hN (fun w hw => hX w (.inr hw)) v hv
      simp [hq v this.1 this.2]
  have hd : (X.2.filter fun v => (M.key v).isNone).countP q = X.2.countP q := by
    rw [List.countP_filter]
    refine List.countP_congr fun v hv => ?_
    cases hk : M.key v with
    | none => simp
    | some k => simp [hq v (hX v (.inr hv)) (by rw [hk]; rfl)]
  rw [gpre_def, gdeg, countP_foldr_ins M hM hq (numer_Q M neg hN hX), List.countP_append, hn, hd]
  simp [gdeg]

include hM hN in
/-- **The degree of a product with a merge**, of a kind with no atom with a key, is the sum of
its factors'. -/
theorem degree_gmulM {a b : GTerm TSig} (ha : CanonBag nm mult inv one (gflat mult inv one a))
    (hb : CanonBag nm mult inv one (gflat mult inv one b)) :
    (SymbolGroup.mk mult (some inv) one []).degree q (M.gmul neg mult inv one a b) =
      (SymbolGroup.mk mult (some inv) one []).degree q a +
        (SymbolGroup.mk mult (some inv) one []).degree q b := by
  rw [Merge.gmul, degree_gNF q fun v hv => (gpre_Q M neg hM hN (ha.gadd hb) v hv).2,
    gdeg_gpre M neg hM hN hq (ha.gadd hb), degree_eq_gdeg, degree_eq_gdeg]
  simp only [gdeg, Engine.Theories.DHGroup.gadd, List.countP_append]
  omega

include hM hN in
/-- …and that of an inverse the negation. -/
theorem degree_ginvM {a : GTerm TSig} (ha : CanonBag nm mult inv one (gflat mult inv one a)) :
    (SymbolGroup.mk mult (some inv) one []).degree q (M.ginv neg mult inv one a) =
      - (SymbolGroup.mk mult (some inv) one []).degree q a := by
  rw [Merge.ginv, degree_gNF q fun v hv => (gpre_Q M neg hM hN ha.swap v hv).2,
    gdeg_gpre M neg hM hN hq ha.swap, degree_eq_gdeg]
  simp only [gdeg, Prod.fst_swap, Prod.snd_swap]
  omega

end Degree

end Canonical

/-! ## Two atoms of one key -/

variable {M} in
/-- A merge's laws hold on fewer atoms when merging keeps them. -/
theorem MergeLaws.restrict {E : Equations TSig} {inT : TSig.FunSym → Bool}
    {Q Q' : GTerm TSig → Prop} (hM : MergeLaws M E mult one inT Q) (hsub : ∀ a, Q' a → Q a)
    (hclosed : ∀ a b c, Q' a → Q' b → Mergeable M a b → M.combine a b = some c → Q' c) :
    MergeLaws M E mult one inT Q' where
  equal := hM.equal
  closed := hclosed
  key_combine a b c k ha hb := hM.key_combine a b c k (hsub a ha) (hsub b hb)
  comm a b ha hb := hM.comm a b (hsub a ha) (hsub b hb)
  assoc a b c k ha hb hc := hM.assoc a b c k (hsub a ha) (hsub b hb) (hsub c hc)
  atom a b c ha hb := hM.atom a b c (hsub a ha) (hsub b hb)
  layer := hM.layer

/-- **Two group atoms of one key add up to their merge**, the unit when they cancel. -/
theorem gmulM_pair {a b : GTerm TSig} (ha : IsGAtom mult inv one a) (hb : IsGAtom mult inv one b)
    (hab : Mergeable M a b) :
    M.gmul neg mult inv one a b = (M.combine b a).getD (.func one []) := by
  have hga : gflat mult inv one a = ([a], []) := gflat_atom ha
  have hgb : gflat mult inv one b = ([b], []) := gflat_atom hb
  have hins : M.ins a [b] = (M.combine b a).toList := by
    simp only [Merge.ins, mergeable_iff.mpr (mergeable_comm.mp hab), ite_true]
    cases M.combine b a <;> rfl
  have hpre : M.gpre neg (gadd ([a], []) ([b], [])) = ((M.combine b a).toList, []) := by
    simp [gpre_def, negs, Engine.Theories.DHGroup.gadd, Merge.ins, hins]
  rw [Merge.gmul, hga, hgb, hpre]
  cases hc : M.combine b a with
  | none => rfl
  | some h =>
      rw [Option.toList_some, gNF_of_reduced (reduced_of_sorted_nil (by simp [Sorted]))]
      rfl

end Tamalean.Metatheory.Theories.SymbolNormalizer
