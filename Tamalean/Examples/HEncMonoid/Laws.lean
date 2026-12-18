module

public import Tamalean.Examples.HEncMonoid.Normalize

/-!
# The laws of homomorphic encryption's normalizer

What the proof library asks of a theory described per symbol (`PerSymbol.Laws`), for `perSymbol`;
everything else the engine and the bridges read it derives (`NormalizedEquationalTheory.ofPerSymbol`,
in `Model.lean`).

* **Adding ciphertexts** (`encMerge_laws`): two ciphertexts under one key equal their merge by the
  homomorphism and AC of `padd`; adding plaintexts is commutative and associative, so merging is;
  a merge is a ciphertext, an atom of `hadd`, built from the parts of the two it merges.
* **Decryption** (`hdec_laws`): `hdec(henc(m, pk(s)), s)` is `m`, a part of its argument.
* **Faithful on the rules** (`rules_agree`): both sides of each of the four rules have one normal
  form.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} (S : Symbols TSig)

/-! ## How each symbol is treated -/

theorem lookup_henc : (perSymbol S).lookup S.henc = some .kept :=
  lookup_of_mem (by simp [perSymbol])
theorem lookup_hdec : (perSymbol S).lookup S.hdec = some (.root (hdecRule S)) :=
  lookup_of_mem (by simp [perSymbol])
theorem lookup_pk : (perSymbol S).lookup S.pk = some .kept :=
  lookup_of_mem (by simp [perSymbol])
theorem lookup_padd : (perSymbol S).lookup S.padd = some (.ac S.pzero none) :=
  lookup_of_mem (by simp [perSymbol])
theorem lookup_pzero : (perSymbol S).lookup S.pzero = some .kept :=
  lookup_of_mem (by simp [perSymbol])
theorem lookup_hadd : (perSymbol S).lookup S.hadd = some (.ac S.hunit (some (encMerge S))) :=
  lookup_of_mem (by simp [perSymbol])
theorem lookup_hunit : (perSymbol S).lookup S.hunit = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem layer_henc : layer (perSymbol S) S.henc = true := layer_of_mem (mem_of_lookup (lookup_henc S))

/-! ## Ciphertexts -/

variable {S}

theorem asEnc_eq_some {henc : TSig.FunSym} {t m k : GTerm TSig} :
    asEnc henc t = some (m, k) ↔ t = .func henc [m, k] := by
  constructor
  · intro h
    match t with
    | .func f [a, b] =>
        simp only [asEnc] at h
        split at h
        · next hf => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [hf, h.1, h.2]
        · cases h
    | .fresh _ | .const _ | .func _ [] | .func _ [_] | .func _ (_ :: _ :: _ :: _) =>
        simp [asEnc] at h
  · rintro rfl; simp [asEnc]

/-- Two atoms merge exactly when they are ciphertexts under one key. -/
theorem mergeable_iff_enc {g f : GTerm TSig} :
    Mergeable (encMerge S) g f ↔ ∃ m m' k, g = .func S.henc [m, k] ∧ f = .func S.henc [m', k] := by
  constructor
  · rintro ⟨k, hg, hf⟩
    obtain ⟨⟨m, k₁⟩, hg', rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨⟨m', k₂⟩, hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    exact ⟨m, m', _, asEnc_eq_some.mp hg', asEnc_eq_some.mp hf'⟩
  · rintro ⟨m, m', k, rfl, rfl⟩
    exact ⟨k, by simp [encMerge, asEnc], by simp [encMerge, asEnc]⟩

theorem combine_enc (m m' k k' : GTerm TSig) :
    (encMerge S).combine (.func S.henc [m, k]) (.func S.henc [m', k']) =
      some (.func S.henc [mulN S.padd S.pzero m m', k]) := by
  simp [encMerge, asEnc]

theorem key_enc (m k : GTerm TSig) : (encMerge S).key (.func S.henc [m, k]) = some k := by
  simp [encMerge, asEnc]

variable (S)

theorem hasACU_padd : ACU.HasACU (EquationalTheory.equations S) S.padd S.pzero where
  ac := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  unit := List.mem_append_right _ List.mem_cons_self

theorem hasACU_hadd : ACU.HasACU (EquationalTheory.equations S) S.hadd S.hunit where
  ac := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  unit := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The homomorphism, with the plaintexts added by `mulN`. -/
theorem eq_merge (m m' k : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) (.func S.hadd [.func S.henc [m, k], .func S.henc [m', k]])
      (.func S.henc [mulN S.padd S.pzero m m', k]) := by
  have he := EquationalEq.equation (E := EquationalTheory.equations S)
    (lhs := (.func S.hadd [.func S.henc [.metaVar ⟨0⟩, .metaVar ⟨2⟩],
      .func S.henc [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] : GTermPattern TSig))
    (rhs := .func S.henc [.func S.padd [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (List.mem_append_right _ (by simp [rules]))
    (fun id => if id.val = 0 then m else if id.val = 1 then m' else k)
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
    List.map_nil] at he
  exact he.trans (ACU.congr2 S.henc (ACU.eq_encode_insertAll (hasACU_padd S) m m') (.refl _))

/-- **Adding ciphertexts has the laws of a merge.** -/
theorem encMerge_laws :
    MergeLaws (encMerge S) (EquationalTheory.equations S) S.hadd S.hunit (layer (perSymbol S)) where
  equal g f h := by
    obtain ⟨m, m', k, rfl, rfl⟩ := mergeable_iff_enc.mp h
    rw [combine_enc]
    exact eq_merge S m m' k
  key_combine g f h k hg hf hc := by
    obtain ⟨m, m', k', rfl, rfl⟩ := mergeable_iff_enc.mp ⟨k, hg, hf⟩
    rw [combine_enc] at hc
    cases hc
    rw [key_enc] at hg ⊢
    exact hg
  comm g f h := by
    obtain ⟨m, m', k, rfl, rfl⟩ := mergeable_iff_enc.mp h
    rw [combine_enc, combine_enc, DHMonoid.mulN_comm]
  assoc a b c k ha hb hc := by
    obtain ⟨ma, mb, k₁, rfl, rfl⟩ := mergeable_iff_enc.mp ⟨k, ha, hb⟩
    obtain ⟨mb', mc, k₂, h₂, rfl⟩ := mergeable_iff_enc.mp ⟨k, hb, hc⟩
    simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    simp only [combine_enc, oplus, DHMonoid.mulN_assoc]
  atom g f h hm hc := by
    obtain ⟨m, m', k, rfl, rfl⟩ := mergeable_iff_enc.mp hm
    rw [combine_enc] at hc
    cases hc
    exact isAtom_of_lookup (lookup_hadd S) (lookup_henc S) rfl (by simp)
  layer g f h hm hc v hv := by
    obtain ⟨m, m', k, rfl, rfl⟩ := mergeable_iff_enc.mp hm
    rw [combine_enc] at hc
    cases hc
    have hl := layer_henc S
    obtain ⟨a, ha, hva⟩ := (mem_layerAtoms_func_in hl).mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases layerAtoms_mulN (lookup_pzero S) (lookup_padd S) hva with h' | h'
      · exact Or.inl ((mem_layerAtoms_func_in hl).mpr ⟨m, by simp, h'⟩)
      · exact Or.inr ((mem_layerAtoms_func_in hl).mpr ⟨m', by simp, h'⟩)
    · exact Or.inl ((mem_layerAtoms_func_in hl).mpr ⟨_, by simp, hva⟩)

/-- A merge of normal ciphertexts is normal. -/
theorem encMerge_canon : ∀ g g' h, Canon (perSymbol S).top g → Canon (perSymbol S).top g' →
    Mergeable (encMerge S) g g' → (encMerge S).combine g g' = some h → Canon (perSymbol S).top h := by
  intro g g' h hg hg' hm hc
  obtain ⟨m, m', k, rfl, rfl⟩ := mergeable_iff_enc.mp hm
  rw [combine_enc] at hc
  cases hc
  refine canon_kept (lookup_henc S) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact canon_mulN (lookup_pzero S) (lookup_padd S) (canon_args hg _ (by simp))
      (canon_args hg' _ (by simp))
  · exact canon_args hg _ (by simp)

/-! ## Decryption -/

variable {S} in
theorem hdecRule_eq_some {args : List (GTerm TSig)} {t : GTerm TSig} :
    hdecRule S args = some t → ∃ s, args = [.func S.henc [t, .func S.pk [s]], s] := by
  intro h
  match args with
  | [c, s] =>
      simp only [hdecRule] at h
      cases hc : asEnc S.henc c with
      | none => rw [hc] at h; cases h
      | some p =>
          obtain ⟨m, k⟩ := p
          rw [hc] at h
          simp only at h
          split at h
          · next hk => cases h; exact ⟨s, by rw [asEnc_eq_some.mp hc, hk]⟩
          · cases h
  | [] | [_] | _ :: _ :: _ :: _ => simp [hdecRule] at h

theorem hdecRule_henc (m s : GTerm TSig) :
    hdecRule S [.func S.henc [m, .func S.pk [s]], s] = some m := by
  simp [hdecRule, asEnc]

/-- **Decryption has the laws of a rule at the root.** -/
theorem hdec_laws : RootLaws (perSymbol S) (EquationalTheory.equations S) S.hdec (hdecRule S) where
  equal args t h := by
    obtain ⟨s, rfl⟩ := hdecRule_eq_some h
    have he := EquationalEq.equation (E := EquationalTheory.equations S)
      (lhs := (.func S.hdec [.func S.henc [.metaVar ⟨0⟩, .func S.pk [.metaVar ⟨1⟩]],
        .metaVar ⟨1⟩] : GTermPattern TSig))
      (rhs := .metaVar ⟨0⟩) (List.mem_append_right _ (by simp [rules]))
      (fun id => if id.val = 0 then t else s)
    simpa using he
  normal args t hargs h := by
    obtain ⟨s, rfl⟩ := hdecRule_eq_some h
    exact canon_args (hargs (.func S.henc [t, .func S.pk [s]]) (by simp)) t (by simp)
  layer args t h v hv := by
    obtain ⟨s, rfl⟩ := hdecRule_eq_some h
    exact ⟨.func S.henc [t, .func S.pk [s]], by simp,
      (mem_layerAtoms_func_in (layer_henc S)).mpr ⟨t, by simp, hv⟩⟩

/-! ## The laws -/

/-- **The normalizer's laws**, from which `NormalizedEquationalTheory.ofPerSymbol` derives the
rest. -/
theorem laws : Laws (perSymbol S) (EquationalTheory.equations S) (rules S) where
  equations e := by
    show e ∈ Theories.AC.equations S.padd ++ Theories.AC.equations S.hadd ++ rules S ↔
      e ∈ Theories.AC.equations S.hadd ++ Theories.AC.equations S.padd ++ rules S
    simp only [List.mem_append]
    tauto
  rules_freshFree := rfl
  inTheory e he := by
    simp only [EquationalTheory.equations, Theories.AC.equations, rules, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [patInTheory, patInTheoryList, PerSymbol.isOpaque, perSymbol]
  symbols f k h := by
    have h := mem_of_lookup h
    simp only [perSymbol, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · trivial
    · exact hdec_laws S
    · trivial
    · exact ⟨lookup_hunit S, (hasACU_hadd S).unit, encMerge_laws S, encMerge_canon S⟩
    · trivial
    · exact ⟨lookup_pzero S, (hasACU_padd S).unit, noKeys_laws,
        fun g g' _ _ _ hm => absurd hm (not_mergeable_noKeys g g')⟩
    · trivial
  rules_agree e he σ hσ := by
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
        norm_func, canon_norm_eq (hσ _), top_kept (lookup_henc S), top_kept (lookup_pk S),
        top_kept (lookup_pzero S), top_kept (lookup_hunit S), top_mulN (lookup_padd S)]
    · rw [← top_mulN (lookup_padd S)]
      exact ac_unit_right (lookup_padd S) (lookup_pzero S) (noKeys_laws (E := []))
        (fun g g' _ _ _ hm => absurd hm (not_mergeable_noKeys g g')) (hσ _)
    · exact ac_unit_right (lookup_hadd S) (lookup_hunit S) (encMerge_laws S) (encMerge_canon S)
        (hσ _)
    · have hat : ∀ m k : GTerm TSig, ACU.IsAtom S.hadd S.hunit (.func S.henc [m, k]) :=
        fun _ _ => isAtom_of_lookup (lookup_hadd S) (lookup_henc S) rfl (by simp)
      rw [top_ac (lookup_hadd S)]
      show (encMerge S).sum _ _ _ _ = _
      rw [sum_pair (hat _ _) (hat _ _) (mergeable_iff_enc.mpr ⟨_, _, _, rfl, rfl⟩), combine_enc]
      rfl
    · rw [top_root (lookup_hdec S), hdecRule_henc]
      rfl

end Tamalean.Examples.HEncMonoid.HEnc
