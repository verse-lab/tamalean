module

public import Tamalean.Examples.HEncMonoid.Faithful

/-!
# The theory as a rewrite theory modulo AC

`rtheory S`: the certified constructor with the other obligations of an `RTheory`, and its
composability with a model's destructor equations (`rtheory_composable`).

* **Only AC reaches the solver** (`top_acNormal`): normal forms are AC-canonical at `padd` and
  `hadd`.
* **The clash gates** (`gatedShape`): every symbol but the seven is argument-wise, and every symbol
  but `padd`, `hadd` and `hdec` keeps its shape.
* **The alien-head law** (`top_alien_subterm`): a subterm of `top f args`, for `f` one of the
  seven, that is headed by none of them is a subterm of an argument.  It gives the weak freshness
  law (`top_fresh_occurs`).

* **The heads kept** (`keepGate`): `henc` and `pk` keep their shape, so an application of either
  normalizes to an application of it, never to a name.

No tables of variants, no groups and no tower head: the defaults.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Engine.Normalization
  Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} (S : Symbols TSig)

/-! ## Only AC reaches the solver -/

/-- `acTop` reads a declaration only for whether there is one. -/
private theorem acTop_congr {A B : AC.ACSpec TSig} {f : TSig.FunSym}
    (h : (A.declFor f).isSome = (B.declFor f).isSome) (args : List (GTerm TSig)) :
    AC.acTop A f args = AC.acTop B f args := by
  by_cases hl : args.length = 2
  · match args, hl with
    | [b, e], _ =>
        cases hA : A.declFor f <;> cases hB : B.declFor f <;>
          simp_all [AC.acTop]
  · rw [AC.acTop_len A f args hl, AC.acTop_len B f args hl]

private theorem declFor_isSome (f : TSig.FunSym) :
    ((acSpec S).declFor f).isSome = (decide (f = S.padd) || decide (f = S.hadd)) := by
  by_cases hp : f = S.padd
  · subst hp; simp [AC.ACSpec.declFor, acSpec]
  by_cases hh : f = S.hadd
  · subst hh; simp [AC.ACSpec.declFor, acSpec, hp, Ne.symm hp]
  simp [AC.ACSpec.declFor, acSpec, hp, hh, Ne.symm hp, Ne.symm hh]

private theorem acTop_acSpec (f : TSig.FunSym) (args : List (GTerm TSig)) :
    AC.acTop (acSpec S) f args =
      if f = S.padd then AC.acTop (AC.acSpec₁ S.padd) f args
      else AC.acTop (AC.acSpec₁ S.hadd) f args := by
  split
  · next hp =>
      subst hp
      exact acTop_congr (by simp [declFor_isSome, AC.declFor_acSpec₁]) args
  · next hp =>
      refine acTop_congr ?_ args
      by_cases hh : f = S.hadd
      · subst hh; simp [declFor_isSome, AC.declFor_acSpec₁, hp]
      · simp [declFor_isSome, AC.declFor_acSpec₁, hp, hh, Ne.symm hh]

private theorem canon_acSpec {t : GTerm TSig} (h₁ : AC.Canon (AC.acSpec₁ S.padd) t)
    (h₂ : AC.Canon (AC.acSpec₁ S.hadd) t) : AC.Canon (acSpec S) t := by
  induction t using GTerm.inductionOn with
  | fresh n => trivial
  | const s => trivial
  | func f args ih =>
      rw [AC.canon_func] at h₁ h₂ ⊢
      refine ⟨fun a ha => ih a ha (h₁.1 a ha) (h₂.1 a ha), ?_⟩
      rw [acTop_acSpec]
      split
      · exact h₁.2
      · exact h₂.2

/-- **Only AC reaches the solver**: normal forms are AC-normal for `padd` and `hadd`. -/
theorem top_acNormal (t : GTerm TSig) :
    norm (AC.acTop (acSpec S)) (norm (top S) t) = norm (top S) t := by
  have hc := canon_heNorm S t
  have hargs : ∀ f args, Canon (top S) (.func f args) → ∀ a ∈ args, Canon (top S) a :=
    fun _ _ h => canon_args h
  refine AC.canon_norm_eq _ _ (canon_acSpec S ?_ ?_)
  · exact (ACU.canon_ac (op := S.padd) (u := S.pzero) hargs
      (fun t ht => (canon_xflat_padd S t ht).1) (encode_xflat_padd S) _ hc).1
  · exact (ACU.canon_ac (op := S.hadd) (u := S.hunit) hargs
      (fun t ht => (canon_xflat_hadd S t ht).1) (encode_xflat_hadd S) _ hc).1

/-! ## The clash gates -/

private theorem top_of_shapeGate {f : TSig.FunSym} (hf : shapeGate S f = true)
    (args : List (GTerm TSig)) : top S f args = .func f args := by
  simp only [shapeGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  exact top_of_ne S hf.1.1 hf.1.2 hf.2 args

theorem shapeGate_of_opaqueGate {f : TSig.FunSym} (hf : opaqueGate S f = true) :
    shapeGate S f = true := by
  simp only [opaqueGate, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hf
  simp [shapeGate, hf.1.2, hf.1.1.1.2, hf.1.1.1.1.1.2]

/-- The clash gates are sound. -/
theorem gatedShape : GTermPattern.GatedShape (norm (top S)) (opaqueGate S) (shapeGate S) where
  fresh _ := rfl
  const _ := rfl
  shape f hf args := by
    rw [norm_func, top_of_shapeGate S hf]
    simp [Spine.topShape]
  argwise f hf args := by
    rw [norm_func, top_of_shapeGate S (shapeGate_of_opaqueGate S hf)]
  opaque_shape f hf := shapeGate_of_opaqueGate S hf

/-! ## The alien-head law -/

/-- A subterm headed by none of the seven symbols. -/
def Alien (u : GTerm TSig) : Prop := ∀ g bs, u = .func g bs → opaqueGate S g = true

variable {S}

private theorem Alien.not_head {u : GTerm TSig} (h : Alien S u) {g : TSig.FunSym}
    (hg : opaqueGate S g = false) : ¬ ∃ bs, u = .func g bs := by
  rintro ⟨bs, rfl⟩
  have := h _ _ rfl
  rw [hg] at this
  cases this

theorem gate_henc : opaqueGate S S.henc = false := by simp [opaqueGate]
theorem gate_hdec : opaqueGate S S.hdec = false := by simp [opaqueGate]
theorem gate_pk : opaqueGate S S.pk = false := by simp [opaqueGate]
theorem gate_hadd : opaqueGate S S.hadd = false := by simp [opaqueGate]
theorem gate_hunit : opaqueGate S S.hunit = false := by simp [opaqueGate]
theorem gate_padd : opaqueGate S S.padd = false := by simp [opaqueGate]
theorem gate_pzero : opaqueGate S S.pzero = false := by simp [opaqueGate]

theorem shape_henc : shapeGate S S.henc = true := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [shapeGate, h.1.2.2.2.2.1, h.1.2.2.1, h.1.1]

theorem shape_pk : shapeGate S S.pk = true := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [shapeGate, h.2.2.1.2.2.1, h.2.2.1.1, Ne.symm h.2.1.1]

/-- An alien subterm of a sum of plaintexts is a subterm of a summand. -/
theorem alien_subterm_mulN {m k u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (mulN S.padd S.pzero m k)) : u.IsSubterm m ∨ u.IsSubterm k := by
  rcases DHGroup.subterm_encode _ u h with h' | h' | ⟨e, he, hue⟩
  · exact absurd h' (halien.not_head gate_padd)
  · exact absurd ⟨[], h'⟩ (halien.not_head gate_pzero)
  · have he' : e ∈ xflat S.padd S.pzero m ++ xflat S.padd S.pzero k := by
      rcases mem_insertAll.mp he with h'' | h''
      · exact h''
      · simp at h''
    rcases List.mem_append.mp he' with h'' | h''
    · exact Or.inl (hue.trans (ACU.isSubterm_of_mem_xflat h''))
    · exact Or.inr (hue.trans (ACU.isSubterm_of_mem_xflat h''))

/-- Merging exposes subterms of the two ciphertexts only. -/
private theorem alien_merge {g f h u : GTerm TSig} (halien : Alien S u)
    (hm : merge S g f = some h) (hu : u.IsSubterm h) : u.IsSubterm g ∨ u.IsSubterm f := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  cases hu with
  | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_henc)
  | func ha hsub =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · rcases alien_subterm_mulN halien hsub with h' | h'
        · exact Or.inl (.func (by simp) h')
        · exact Or.inr (.func (by simp) h')
      · exact Or.inl (.func (by simp) hsub)

/-- Inserting a factor exposes subterms of the factor or of the list only. -/
private theorem alien_ins {f u : GTerm TSig} (halien : Alien S u) : ∀ {L : List (GTerm TSig)}
    {v : GTerm TSig}, v ∈ ins S f L → u.IsSubterm v → u.IsSubterm f ∨ ∃ w ∈ L, u.IsSubterm w
  | [], v, hv, hu => by
      rw [ins, List.mem_singleton] at hv; subst hv; exact Or.inl hu
  | g :: gs, v, hv, hu => by
      unfold ins at hv
      cases hm : merge S g f with
      | some h =>
          rw [hm] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · rcases alien_merge halien hm hu with h' | h'
            · exact Or.inr ⟨g, by simp, h'⟩
            · exact Or.inl h'
          · exact Or.inr ⟨v, List.mem_cons_of_mem g hv, hu⟩
      | none =>
          rw [hm] at hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr ⟨_, by simp, hu⟩
          · rcases alien_ins halien hv hu with h | ⟨w, hw, h⟩
            · exact Or.inl h
            · exact Or.inr ⟨w, List.mem_cons_of_mem g hw, h⟩

private theorem alien_foldr {u : GTerm TSig} (halien : Alien S u) (L : List (GTerm TSig)) :
    ∀ {M : List (GTerm TSig)} {v : GTerm TSig}, v ∈ M.foldr (ins S) L → u.IsSubterm v →
      (∃ w ∈ L, u.IsSubterm w) ∨ ∃ w ∈ M, u.IsSubterm w
  | [], v, hv, hu => Or.inl ⟨v, hv, hu⟩
  | m :: ms, v, hv, hu => by
      rw [List.foldr_cons] at hv
      rcases alien_ins halien hv hu with h | ⟨w, hw, h⟩
      · exact Or.inr ⟨m, by simp, h⟩
      · rcases alien_foldr halien L hw h with h' | ⟨w', hw', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨w', List.mem_cons_of_mem m hw', h'⟩

/-- An alien subterm of a sum of ciphertexts is a subterm of a summand. -/
theorem alien_subterm_haddTop {a b u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (haddTop S a b)) : u.IsSubterm a ∨ u.IsSubterm b := by
  rcases DHGroup.subterm_encode _ u h with h' | h' | ⟨e, he, hue⟩
  · exact absurd h' (halien.not_head gate_hadd)
  · exact absurd ⟨[], h'⟩ (halien.not_head gate_hunit)
  · have he' : e ∈ (xflat S.hadd S.hunit b).foldr (ins S) (xflat S.hadd S.hunit a) := by
      rcases mem_insertAll.mp he with h'' | h''
      · exact h''
      · simp at h''
    rcases alien_foldr halien _ he' hue with ⟨w, hw, h''⟩ | ⟨w, hw, h''⟩
    · exact Or.inl (h''.trans (ACU.isSubterm_of_mem_xflat hw))
    · exact Or.inr (h''.trans (ACU.isSubterm_of_mem_xflat hw))

/-- An alien subterm of a decryption is a subterm of an argument. -/
theorem alien_subterm_hdecTop {c s u : GTerm TSig} (halien : Alien S u)
    (h : u.IsSubterm (hdecTop S c s)) : u.IsSubterm c ∨ u.IsSubterm s := by
  rcases hdecTop_cases S c s with ⟨m, rfl, he⟩ | ⟨-, he⟩
  · rw [he] at h; exact Or.inl (.func (by simp) h)
  · rw [he] at h
    cases h with
    | refl => exact absurd ⟨_, rfl⟩ (halien.not_head gate_hdec)
    | func ha hsub =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hsub
        · exact Or.inr hsub

variable (S)

/-- **The alien-head law of `top`**: at one of the seven symbols, a subterm of the result headed by
none of them is a subterm of an argument. -/
theorem top_alien_subterm (f : TSig.FunSym) (hf : opaqueGate S f = false)
    (args : List (GTerm TSig)) (u : GTerm TSig) (hu : u.IsSubterm (top S f args))
    (halien : ∀ g bs, u = .func g bs → opaqueGate S g = true) : ∃ a ∈ args, u.IsSubterm a := by
  have halien' : Alien S u := halien
  by_cases h₁ : (f = S.padd ∨ f = S.hadd ∨ f = S.hdec) ∧ args.length = 2
  · obtain ⟨hf', hl⟩ := h₁
    match args, hl with
    | [a, b], _ =>
        have key : u.IsSubterm a ∨ u.IsSubterm b → ∃ c ∈ [a, b], u.IsSubterm c := fun h =>
          h.elim (fun h => ⟨a, by simp, h⟩) (fun h => ⟨b, by simp, h⟩)
        rcases hf' with rfl | rfl | rfl
        · rw [top_padd] at hu; exact key (alien_subterm_mulN halien' hu)
        · rw [top_hadd] at hu; exact key (alien_subterm_haddTop halien' hu)
        · rw [top_hdec] at hu; exact key (alien_subterm_hdecTop halien' hu)
  rw [top_id S f args h₁] at hu
  cases hu with
  | refl =>
      have := halien f args rfl
      rw [hf] at this
      cases this
  | func ha hsub => exact ⟨_, ha, hsub⟩

/-- **The alien-head law of the normalizer**. -/
theorem top_opaque_occurs : NormOpaqueOccurs (norm (top S)) (fun f => !opaqueGate S f) := by
  intro f args hf g bs h hg
  have hf' : opaqueGate S f = false := by simpa using hf
  have hg' : opaqueGate S g = true := by simpa using hg
  rw [norm_func] at h
  obtain ⟨c, hcm, hsub⟩ := top_alien_subterm S f hf' _ (.func g bs) (by rw [h]; exact .refl _)
    (fun _ _ heq => by cases heq; exact hg')
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
  exact ⟨a, ha, hsub⟩

/-- **The weak freshness law**: a fresh name is headed by no symbol.  (The strong law fails:
`hdec(henc(~n, pk(k)), k)` normalizes to `~n`.) -/
theorem top_fresh_occurs : NormFreshOccurs (norm (top S)) := by
  intro f args n h
  rw [norm_func] at h
  cases hf : opaqueGate S f
  · obtain ⟨c, hcm, hsub⟩ := top_alien_subterm S f hf _ (.fresh n) (by rw [h]; exact .refl _)
      (fun _ _ heq => by cases heq)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hsub⟩
  · rw [top_of_shapeGate S (shapeGate_of_opaqueGate S hf)] at h
    cases h

/-! ## The rewrite theory -/

/-- **The theory as a rewrite theory modulo AC**: AC for `padd` and `hadd`, the four other
equations, the certified constructor, the heads kept and the alien-head law. -/
def rtheory : RTheory TSig where
  ac := acSpec S
  rules := rules S
  top := top S
  cert := top_cert S
  rules_freshFree := rfl
  fresh_occurs := top_fresh_occurs S
  acNormal := top_acNormal S
  subtermNormal := top_subtermNormal S
  isOpaque := opaqueGate S
  shapeSafe := shapeGate S
  gated := gatedShape S
  acInTheory d hd := by
    simp only [acSpec, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact gate_padd
    · exact gate_hadd
  keepsHead := keepGate S
  keepsHead_sound f h := by
    simp only [keepGate, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl
    · exact ⟨gate_henc, keepsHead_of_gated (gatedShape S) shape_henc⟩
    · exact ⟨gate_pk, keepsHead_of_gated (gatedShape S) shape_pk⟩
  alienHead := true
  alienHead_sound _ := top_opaque_occurs S

theorem rtheory_equations : (rtheory S).equations = EquationalTheory.equations S := rfl

theorem rtheory_equations_inTheory :
    ∀ e ∈ (rtheory S).equations,
      patInTheory (rtheory S).isOpaque e.1 = true ∧
        patInTheory (rtheory S).isOpaque e.2 = true := by
  intro e he
  have h1 : (rtheory S).isOpaque S.henc = false := gate_henc
  have h2 : (rtheory S).isOpaque S.hdec = false := gate_hdec
  have h3 : (rtheory S).isOpaque S.pk = false := gate_pk
  have h4 : (rtheory S).isOpaque S.hadd = false := gate_hadd
  have h5 : (rtheory S).isOpaque S.hunit = false := gate_hunit
  have h6 : (rtheory S).isOpaque S.padd = false := gate_padd
  have h7 : (rtheory S).isOpaque S.pzero = false := gate_pzero
  rw [rtheory_equations] at he
  simp only [EquationalTheory.equations, Theories.AC.equations, rules, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [patInTheory, patInTheoryList, h1, h2, h3, h4, h5, h6, h7]

/-- **The theory is composable** with a model's destructor equations
(`RTheory.withDestructors`). -/
theorem rtheory_composable : (rtheory S).Composable where
  topCanon := top_topCanon S
  alien_subterm := top_alien_subterm S
  equations_inTheory := rtheory_equations_inTheory S

end Tamalean.Examples.HEncMonoid.HEnc
