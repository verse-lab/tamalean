module

public import Tamalean.Examples.HEncMonoid.NormalForm

/-!
# The normalizer decides exactly the theory

`top` is a certified normalizing constructor for the theory's equations (`top_cert`), so two terms
are equal modulo the theory exactly when their normal forms are (`heNorm_isNormalizingFor`).

* **Faithful** (`top_equations_agree`): both sides of every equation have one normal form.  The sum
  of ciphertexts is commutative and associative on normal forms (`haddTop_comm`, `haddTop_swap`)
  since its result is determined by what its factors add up to (`eq_of_denEq`).
* **Sound** (`top_stays_equal`): `top` only rewrites by the equations.  Inserting a factor is AC
  plus, when it merges, the homomorphism (`eq_ins`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Engine.Normalization
  Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} (S : Symbols TSig)

/-! ## Faithful -/

section Agree

/-- The factors of a sum of canonical terms: sorted, without two ciphertexts under one key, and
adding up to the factors of both. -/
theorem haddTop_factors {a b : GTerm TSig} (ha : Canon (top S) a) :
    Sorted (xflat S.hadd S.hunit (haddTop S a b)) ∧
      NoMerge S (xflat S.hadd S.hunit (haddTop S a b)) ∧
      DenEq S (xflat S.hadd S.hunit (haddTop S a b))
        (xflat S.hadd S.hunit a ++ xflat S.hadd S.hunit b) := by
  rw [xflat_haddTop]
  exact ⟨insertAll_sorted _ sorted_nil,
    noMerge_perm S (perm_insertAll_nil _).symm
      (noMerge_foldr S (canon_xflat_hadd S a ha).2.2 _),
    (DenEq.of_perm (perm_insertAll_nil _)).trans (denEq_foldr S _ _)⟩

/-- Two sums of canonical terms whose factors add up to the same are equal. -/
theorem haddTop_eq {a b c d : GTerm TSig} (ha : Canon (top S) a) (hc : Canon (top S) c)
    (h : DenEq S (xflat S.hadd S.hunit a ++ xflat S.hadd S.hunit b)
      (xflat S.hadd S.hunit c ++ xflat S.hadd S.hunit d)) :
    haddTop S a b = haddTop S c d := by
  have h₁ := haddTop_factors S (b := b) ha
  have h₂ := haddTop_factors S (b := d) hc
  rw [← encode_xflat_haddTop S a b, ← encode_xflat_haddTop S c d,
    eq_of_denEq S h₁.1 h₂.1 h₁.2.1 h₂.2.1 ((h₁.2.2.trans h).trans h₂.2.2.symm)]

theorem haddTop_comm {a b : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b) :
    haddTop S a b = haddTop S b a :=
  haddTop_eq S ha hb (DenEq.of_perm List.perm_append_comm)

/-- The reordering equation on canonical terms. -/
theorem haddTop_swap {a b c : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b)
    (hc : Canon (top S) c) :
    haddTop S (haddTop S a b) c = haddTop S (haddTop S a c) b := by
  refine haddTop_eq S (canon_haddTop S ha hb) (canon_haddTop S ha hc) ?_
  refine (DenEq.append (haddTop_factors S (b := b) ha).2.2 (DenEq.refl _)).trans ?_
  refine DenEq.trans ?_ (DenEq.append (haddTop_factors S (b := c) ha).2.2 (DenEq.refl _)).symm
  refine DenEq.of_perm ?_
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-- `hunit` is a unit of `haddTop` on canonical terms. -/
theorem haddTop_hunit {a : GTerm TSig} (ha : Canon (top S) a) :
    haddTop S a (.func S.hunit []) = a := by
  have hs := (canon_xflat_hadd S a ha).1
  unfold haddTop
  rw [ACU.xflat_unit, List.foldr_nil, insertAll_of_sorted hs,
    encode_xflat_hadd S a ha]

/-- `pzero` is a unit of `mulN` on canonical terms. -/
theorem mulN_pzero {a : GTerm TSig} (ha : Canon (top S) a) :
    mulN S.padd S.pzero a (.func S.pzero []) = a :=
  DHMonoid.mulN_one_right (canon_xflat_padd S a ha).1 (encode_xflat_padd S a ha)

/-- Two ciphertexts under one key, added. -/
theorem haddTop_henc (m m' k : GTerm TSig) :
    haddTop S (.func S.henc [m, k]) (.func S.henc [m', k]) =
      .func S.henc [mulN S.padd S.pzero m m', k] := by
  unfold haddTop
  rw [ACU.xflat_atom (isAtom_henc S m k), ACU.xflat_atom (isAtom_henc S m' k)]
  simp [ins, merge]
  rfl

/-- **`NormalizerCert.equations_agree`**. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ EquationalTheory.equations S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hc : ∀ i, Canon (top S) (norm (top S) (tv i)) := fun i => canon_heNorm S _
  simp only [EquationalTheory.equations, Theories.AC.equations, rules, List.cons_append,
    List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_padd, top_hadd, top_hdec, top_henc, top_pk, top_nil]
  · rw [DHMonoid.mulN_assoc, DHMonoid.mulN_assoc, DHMonoid.mulN_comm (norm (top S) (tv ⟨1⟩))]
  · exact DHMonoid.mulN_comm _ _
  · exact haddTop_swap S (hc _) (hc _) (hc _)
  · exact haddTop_comm S (hc _) (hc _)
  · exact mulN_pzero S (hc _)
  · exact haddTop_hunit S (hc _)
  · exact haddTop_henc S _ _ _
  · exact hdecTop_henc S _ _

end Agree

/-! ## Sound -/

section Steps

theorem hasACU_padd : ACU.HasACU (EquationalTheory.equations S) S.padd S.pzero where
  ac := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  unit := List.mem_append_right _ List.mem_cons_self

theorem hasACU_hadd : ACU.HasACU (EquationalTheory.equations S) S.hadd S.hunit where
  ac := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  unit := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The homomorphism, with the plaintexts added by `mulN`. -/
theorem eq_merge {g f h : GTerm TSig} (hm : merge S g f = some h) :
    EquationalEq (EquationalTheory.equations S) (.func S.hadd [g, f]) h := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  have he := EquationalEq.equation (E := EquationalTheory.equations S)
    (lhs := (.func S.hadd [.func S.henc [.metaVar ⟨0⟩, .metaVar ⟨2⟩],
      .func S.henc [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig))
    (rhs := .func S.henc [.func S.padd [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (List.mem_append_right _ (by simp [rules]))
    (fun id => if id.val = 0 then m else if id.val = 1 then m' else k)
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
    List.map_nil] at he
  refine he.trans (ACU.congr2 S.henc ?_ (.refl _))
  exact ACU.eq_encode_insertAll (hasACU_padd S) m m'

/-- **Inserting a factor is derivable.** -/
theorem eq_ins (f : GTerm TSig) : ∀ R : List (GTerm TSig),
    EquationalEq (EquationalTheory.equations S) (encode S.hadd S.hunit (f :: R))
      (encode S.hadd S.hunit (ins S f R))
  | [] => .refl _
  | g :: gs => by
      have hA := hasACU_hadd S
      refine (ACU.eq_encode_perm hA (List.Perm.swap g f gs)).trans ?_
      refine (ACU.eq_encode_cons hA g (f :: gs)).trans ?_
      unfold ins
      cases hm : merge S g f with
      | some h =>
          refine (ACU.congr2 S.hadd (.refl g) (ACU.eq_encode_cons hA f gs)).trans ?_
          refine (ACU.eq_assoc hA g f _).trans ?_
          refine (ACU.congr2 S.hadd (eq_merge S hm) (.refl _)).trans ?_
          exact (ACU.eq_encode_cons hA h gs).symm
      | none =>
          refine (ACU.congr2 S.hadd (.refl g) (eq_ins f gs)).trans ?_
          exact (ACU.eq_encode_cons hA g _).symm

theorem eq_foldr_ins (R : List (GTerm TSig)) : ∀ M : List (GTerm TSig),
    EquationalEq (EquationalTheory.equations S) (encode S.hadd S.hunit (R ++ M))
      (encode S.hadd S.hunit (M.foldr (ins S) R))
  | [] => by rw [List.append_nil, List.foldr_nil]; exact .refl _
  | m :: M => by
      have hA := hasACU_hadd S
      refine (ACU.eq_encode_perm hA List.perm_middle).trans ?_
      refine (ACU.eq_encode_cons hA m _).trans ?_
      refine (ACU.congr2 S.hadd (.refl m) (eq_foldr_ins R M)).trans ?_
      refine (ACU.eq_encode_cons hA m _).symm.trans ?_
      rw [List.foldr_cons]
      exact eq_ins S m _

/-- A `hadd` node equals the sum `haddTop` computes. -/
theorem eq_haddTop (a b : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.hadd [a, b]) (haddTop S a b) := by
  have hA := hasACU_hadd S
  refine (ACU.eq_encode_xflat hA _).trans ?_
  rw [ACU.xflat_app]
  refine (eq_foldr_ins S _ _).trans ?_
  exact ACU.eq_encode_perm hA (perm_insertAll_nil _).symm

/-- A `hdec` node equals what `hdecTop` computes. -/
theorem eq_hdecTop (c s : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.hdec [c, s]) (hdecTop S c s) := by
  rcases hdecTop_cases S c s with ⟨m, rfl, he⟩ | ⟨-, he⟩
  · rw [he]
    have h := EquationalEq.equation (E := EquationalTheory.equations S)
      (lhs := (.func S.hdec [.func S.henc [.metaVar ⟨0⟩, .func S.pk [.metaVar ⟨1⟩]],
        .metaVar ⟨1⟩] : GTermPattern TSig))
      (rhs := .metaVar ⟨0⟩) (List.mem_append_right _ (by simp [rules]))
      (fun id => if id.val = 0 then m else s)
    simpa using h
  · rw [he]; exact .refl _

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal :
    ∀ f args, EquationalEq (EquationalTheory.equations S) (.func f args) (top S f args) := by
  intro f args
  by_cases h : (f = S.padd ∨ f = S.hadd ∨ f = S.hdec) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl with
    | [a, b], _ =>
        rcases hf with rfl | rfl | rfl
        · rw [top_padd]; exact ACU.eq_encode_insertAll (hasACU_padd S) a b
        · rw [top_hadd]; exact eq_haddTop S a b
        · rw [top_hdec]; exact eq_hdecTop S a b
  · rw [top_id S f args h]; exact .refl _

end Steps

/-! ## The certificate -/

/-- **`top` is a certified normalizing constructor for the theory**: sound and faithful. -/
theorem top_cert : NormalizerCert (EquationalTheory.equations S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal S

/-- **Equality modulo the theory is equality of normal forms.** -/
theorem heNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (heNorm S) :=
  isNormalizingFor (top_cert S)

end Tamalean.Examples.HEncMonoid.HEnc
