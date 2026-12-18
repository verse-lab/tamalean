module

public import Tamalean.Examples.HEncMonoid.Normalize

/-!
# The normal forms of homomorphic encryption

* **The factors of a sum** (`ins`, `NoMerge`): inserting a factor merges it into the first
  ciphertext under its key, or appends it (`ins_cases`); a list where no two ciphertexts share a
  key keeps that property (`noMerge_ins`).
* **What a list of factors adds up to** (`DenEq`): its factors that are no ciphertext, up to
  order, and per key the sum of the plaintexts of its ciphertexts under it (`encAt`).  Inserting a
  factor adds it (`denEq_ins`), and a sorted list without two ciphertexts under one key is
  determined by what it adds up to (`eq_of_denEq`).
* **Canonical terms** (`Canon (top S)`, every node a fixed point of `top`): `top` maps canonical
  arguments to canonical results (`top_topCanon`).  A canonical term's atoms at `padd` are sorted
  and canonical (`canon_xflat_padd`); its factors at `hadd` are sorted, canonical, and no two
  ciphertexts among them share a key (`canon_xflat_hadd`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Engine.Normalization
  Tamalean.Metatheory.Normalization Tamalean.Metatheory.Theories
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature}

/-! ## Distinctness -/

namespace Symbols

variable (S : Symbols TSig)

private theorem ne_all :
    (S.henc ≠ S.hdec ∧ S.henc ≠ S.pk ∧ S.henc ≠ S.hadd ∧ S.henc ≠ S.hunit ∧ S.henc ≠ S.padd ∧
      S.henc ≠ S.pzero) ∧
    (S.hdec ≠ S.pk ∧ S.hdec ≠ S.hadd ∧ S.hdec ≠ S.hunit ∧ S.hdec ≠ S.padd ∧ S.hdec ≠ S.pzero) ∧
    (S.pk ≠ S.hadd ∧ S.pk ≠ S.hunit ∧ S.pk ≠ S.padd ∧ S.pk ≠ S.pzero) ∧
    (S.hadd ≠ S.hunit ∧ S.hadd ≠ S.padd ∧ S.hadd ≠ S.pzero) ∧
    (S.hunit ≠ S.padd ∧ S.hunit ≠ S.pzero) ∧ S.padd ≠ S.pzero := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem henc_ne_hdec : S.henc ≠ S.hdec := S.ne_all.1.1
theorem henc_ne_pk : S.henc ≠ S.pk := S.ne_all.1.2.1
theorem henc_ne_hadd : S.henc ≠ S.hadd := S.ne_all.1.2.2.1
theorem henc_ne_hunit : S.henc ≠ S.hunit := S.ne_all.1.2.2.2.1
theorem henc_ne_padd : S.henc ≠ S.padd := S.ne_all.1.2.2.2.2.1
theorem henc_ne_pzero : S.henc ≠ S.pzero := S.ne_all.1.2.2.2.2.2
theorem hdec_ne_pk : S.hdec ≠ S.pk := S.ne_all.2.1.1
theorem hdec_ne_hadd : S.hdec ≠ S.hadd := S.ne_all.2.1.2.1
theorem hdec_ne_hunit : S.hdec ≠ S.hunit := S.ne_all.2.1.2.2.1
theorem hdec_ne_padd : S.hdec ≠ S.padd := S.ne_all.2.1.2.2.2.1
theorem hdec_ne_pzero : S.hdec ≠ S.pzero := S.ne_all.2.1.2.2.2.2
theorem pk_ne_hadd : S.pk ≠ S.hadd := S.ne_all.2.2.1.1
theorem pk_ne_hunit : S.pk ≠ S.hunit := S.ne_all.2.2.1.2.1
theorem pk_ne_padd : S.pk ≠ S.padd := S.ne_all.2.2.1.2.2.1
theorem pk_ne_pzero : S.pk ≠ S.pzero := S.ne_all.2.2.1.2.2.2
theorem hadd_ne_hunit : S.hadd ≠ S.hunit := S.ne_all.2.2.2.1.1
theorem hadd_ne_padd : S.hadd ≠ S.padd := S.ne_all.2.2.2.1.2.1
theorem hadd_ne_pzero : S.hadd ≠ S.pzero := S.ne_all.2.2.2.1.2.2
theorem hunit_ne_padd : S.hunit ≠ S.padd := S.ne_all.2.2.2.2.1.1
theorem hunit_ne_pzero : S.hunit ≠ S.pzero := S.ne_all.2.2.2.2.1.2
theorem padd_ne_pzero : S.padd ≠ S.pzero := S.ne_all.2.2.2.2.2

end Symbols

/-! ## The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_padd (a b : GTerm TSig) : top S S.padd [a, b] = mulN S.padd S.pzero a b := by
  simp [top]

@[simp] theorem top_hadd (a b : GTerm TSig) : top S S.hadd [a, b] = haddTop S a b := by
  simp [top, S.hadd_ne_padd]

@[simp] theorem top_hdec (a b : GTerm TSig) : top S S.hdec [a, b] = hdecTop S a b := by
  simp [top, S.hdec_ne_padd, S.hdec_ne_hadd]

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- Away from a binary `padd`, `hadd` or `hdec` node, `top` is `GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ ((f = S.padd ∨ f = S.hadd ∨ f = S.hdec) ∧ args.length = 2)) :
    top S f args = .func f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
      have h1 : f ≠ S.padd := fun hf => h ⟨Or.inl hf, rfl⟩
      have h2 : f ≠ S.hadd := fun hf => h ⟨Or.inr (Or.inl hf), rfl⟩
      have h3 : f ≠ S.hdec := fun hf => h ⟨Or.inr (Or.inr hf), rfl⟩
      simp [top, h1, h2, h3]
  | _ :: _ :: _ :: _ => rfl

theorem top_of_ne {f : TSig.FunSym} (h1 : f ≠ S.padd) (h2 : f ≠ S.hadd) (h3 : f ≠ S.hdec)
    (args : List (GTerm TSig)) : top S f args = .func f args :=
  top_id S f args fun h => h.1.elim h1 fun h' => h'.elim h2 h3

@[simp] theorem top_henc (args : List (GTerm TSig)) : top S S.henc args = .func S.henc args :=
  top_of_ne S S.henc_ne_padd S.henc_ne_hadd S.henc_ne_hdec args

@[simp] theorem top_pk (args : List (GTerm TSig)) : top S S.pk args = .func S.pk args :=
  top_of_ne S S.pk_ne_padd S.pk_ne_hadd S.hdec_ne_pk.symm args

end Shape

/-! ## Ciphertexts -/

section Enc

@[simp] theorem asEnc_func (henc : TSig.FunSym) (m k : GTerm TSig) :
    asEnc henc (.func henc [m, k]) = some (m, k) := by
  simp [asEnc]

theorem asEnc_eq_some {henc : TSig.FunSym} {t m k : GTerm TSig} :
    asEnc henc t = some (m, k) ↔ t = .func henc [m, k] := by
  constructor
  · intro h
    match t with
    | .metaVar e => exact e.elim
    | .fresh _ => simp [asEnc] at h
    | .const _ => simp [asEnc] at h
    | .func _ [] => simp [asEnc] at h
    | .func _ [_] => simp [asEnc] at h
    | .func f [a, b] =>
        simp only [asEnc] at h
        split at h
        · next hf => simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [hf, h.1, h.2]
        · cases h
    | .func _ (_ :: _ :: _ :: _) => simp [asEnc] at h
  · rintro rfl; simp

theorem asEnc_eq_none {henc : TSig.FunSym} {t : GTerm TSig} :
    asEnc henc t = none ↔ ∀ m k, t ≠ .func henc [m, k] := by
  constructor
  · intro h m k ht; subst ht; simp at h
  · intro h
    cases hc : asEnc henc t with
    | none => rfl
    | some p => obtain ⟨m, k⟩ := p; exact absurd (asEnc_eq_some.mp hc) (h m k)

variable (S : Symbols TSig)

/-- Two ciphertexts under one key. -/
def SameKey (g f : GTerm TSig) : Prop :=
  ∃ m m' k, g = .func S.henc [m, k] ∧ f = .func S.henc [m', k]

theorem sameKey_comm {g f : GTerm TSig} : SameKey S g f ↔ SameKey S f g := by
  constructor <;> rintro ⟨m, m', k, rfl, rfl⟩ <;> exact ⟨_, _, _, rfl, rfl⟩

theorem merge_eq_some {g f h : GTerm TSig} :
    merge S g f = some h ↔ ∃ m m' k, g = .func S.henc [m, k] ∧ f = .func S.henc [m', k] ∧
      h = .func S.henc [mulN S.padd S.pzero m m', k] := by
  constructor
  · intro hm
    unfold merge at hm
    cases hg : asEnc S.henc g with
    | none => rw [hg] at hm; cases hm
    | some p =>
        cases hf : asEnc S.henc f with
        | none => rw [hg, hf] at hm; cases hm
        | some q =>
            obtain ⟨m, k⟩ := p
            obtain ⟨m', k'⟩ := q
            rw [hg, hf] at hm
            simp only at hm
            split at hm
            · next hk =>
                subst hk
                exact ⟨m, m', k, asEnc_eq_some.mp hg, asEnc_eq_some.mp hf,
                  (Option.some.inj hm).symm⟩
            · cases hm
  · rintro ⟨m, m', k, rfl, rfl, rfl⟩
    simp [merge]

theorem merge_eq_none {g f : GTerm TSig} : merge S g f = none ↔ ¬ SameKey S g f := by
  constructor
  · rintro hm ⟨m, m', k, rfl, rfl⟩
    simp [merge] at hm
  · intro hs
    cases hm : merge S g f with
    | none => rfl
    | some h =>
        obtain ⟨m, m', k, rfl, rfl, -⟩ := (merge_eq_some S).mp hm
        exact absurd ⟨m, m', k, rfl, rfl⟩ hs

theorem sameKey_of_merge {g f h : GTerm TSig} (hm : merge S g f = some h) : SameKey S g f := by
  obtain ⟨m, m', k, rfl, rfl, -⟩ := (merge_eq_some S).mp hm
  exact ⟨m, m', k, rfl, rfl⟩

/-- A merged ciphertext has the key of the ciphertext it replaces. -/
theorem sameKey_merge {g f h : GTerm TSig} (hm : merge S g f = some h) (u : GTerm TSig) :
    SameKey S h u ↔ SameKey S g u := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  constructor
  · rintro ⟨a, b, c, ha, rfl⟩
    simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at ha
    exact ⟨m, b, c, by rw [ha.2], rfl⟩
  · rintro ⟨a, b, c, ha, rfl⟩
    simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at ha
    exact ⟨_, b, c, by rw [ha.2], rfl⟩

end Enc

/-! ## Inserting a factor -/

section Ins

variable (S : Symbols TSig)

/-- **Inserting a factor** merges it into the first ciphertext under its key, or appends it. -/
theorem ins_cases (f : GTerm TSig) : ∀ R : List (GTerm TSig),
    (∃ l₁ g l₂ h, R = l₁ ++ g :: l₂ ∧ (∀ u ∈ l₁, ¬ SameKey S u f) ∧ merge S g f = some h ∧
        ins S f R = l₁ ++ h :: l₂) ∨
      ((∀ u ∈ R, ¬ SameKey S u f) ∧ ins S f R = R ++ [f])
  | [] => Or.inr ⟨by simp, rfl⟩
  | g :: gs => by
      cases hm : merge S g f with
      | some h => exact Or.inl ⟨[], g, gs, h, rfl, by simp, hm, by simp [ins, hm]⟩
      | none =>
          have hg : ¬ SameKey S g f := (merge_eq_none S).mp hm
          rcases ins_cases f gs with ⟨l₁, g', l₂, h, rfl, hl, hm', hi⟩ | ⟨hl, hi⟩
          · refine Or.inl ⟨g :: l₁, g', l₂, h, rfl, ?_, hm', by simp [ins, hm, hi]⟩
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hg
            · exact hl u hu
          · refine Or.inr ⟨?_, by simp [ins, hm, hi]⟩
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hg
            · exact hl u hu

/-- Inserting a factor into a list where no factor shares its key appends it. -/
theorem ins_of_forall {f : GTerm TSig} {R : List (GTerm TSig)} (h : ∀ u ∈ R, ¬ SameKey S u f) :
    ins S f R = R ++ [f] := by
  rcases ins_cases S f R with ⟨l₁, g, l₂, hh, rfl, -, hm, -⟩ | ⟨-, hi⟩
  · exact absurd (sameKey_of_merge S hm) (h g (by simp))
  · exact hi

/-- No two ciphertexts of the list share a key. -/
def NoMerge (L : List (GTerm TSig)) : Prop := L.Pairwise fun a b => ¬ SameKey S a b

theorem noMerge_perm {L L' : List (GTerm TSig)} (hp : L.Perm L') (h : NoMerge S L) :
    NoMerge S L' :=
  (hp.pairwise_iff fun hab hba => hab ((sameKey_comm S).mp hba)).mp h

/-- **Inserting keeps a list without two ciphertexts under one key so.** -/
theorem noMerge_ins (f : GTerm TSig) {R : List (GTerm TSig)} (hR : NoMerge S R) :
    NoMerge S (ins S f R) := by
  rcases ins_cases S f R with ⟨l₁, g, l₂, h, rfl, -, hm, hi⟩ | ⟨hl, hi⟩
  · rw [hi]
    unfold NoMerge at hR ⊢
    rw [List.pairwise_append, List.pairwise_cons] at hR ⊢
    obtain ⟨h₁, ⟨hg, h₂⟩, h₃⟩ := hR
    refine ⟨h₁, ⟨fun b hb hs => hg b hb ((sameKey_merge S hm b).mp hs), h₂⟩, ?_⟩
    intro a ha b hb hs
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h₃ a ha g (by simp)
        ((sameKey_comm S).mpr (((sameKey_merge S hm a).mp ((sameKey_comm S).mp hs))))
    · exact h₃ a ha b (by simp [hb]) hs
  · rw [hi]
    unfold NoMerge at hR ⊢
    rw [List.pairwise_append]
    exact ⟨hR, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact hl a ha⟩

theorem noMerge_foldr {R : List (GTerm TSig)} (hR : NoMerge S R) :
    ∀ M : List (GTerm TSig), NoMerge S (M.foldr (ins S) R)
  | [] => hR
  | b :: M => by rw [List.foldr_cons]; exact noMerge_ins S b (noMerge_foldr hR M)

/-- A property of factors that merging keeps holds of every factor of an insertion. -/
theorem forall_ins {P : GTerm TSig → Prop}
    (hmerge : ∀ g f h, P g → P f → merge S g f = some h → P h) {f : GTerm TSig} (hf : P f) :
    ∀ {R : List (GTerm TSig)}, (∀ v ∈ R, P v) → ∀ v ∈ ins S f R, P v
  | [], _ => by simpa [ins] using hf
  | g :: gs, hR => by
      intro v hv
      simp only [ins] at hv
      split at hv
      · next h hm =>
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hmerge g f v (hR g (by simp)) hf hm
          · exact hR v (by simp [hv])
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact hR v (by simp)
        · exact forall_ins hmerge hf (fun w hw => hR w (by simp [hw])) v hv

theorem forall_foldr_ins {P : GTerm TSig → Prop}
    (hmerge : ∀ g f h, P g → P f → merge S g f = some h → P h) {R : List (GTerm TSig)}
    (hR : ∀ v ∈ R, P v) : ∀ {M : List (GTerm TSig)}, (∀ v ∈ M, P v) →
      ∀ v ∈ M.foldr (ins S) R, P v
  | [], _ => hR
  | b :: M, hM => by
      rw [List.foldr_cons]
      exact forall_ins S hmerge (hM b (by simp))
        (forall_foldr_ins hmerge hR (fun w hw => hM w (by simp [hw])))

end Ins

/-! ## What a list of factors adds up to -/

section Den

variable (S : Symbols TSig)

/-- The factors that are no ciphertext. -/
def aliens (L : List (GTerm TSig)) : List (GTerm TSig) :=
  L.filter fun v => (asEnc S.henc v).isNone

/-- The plaintext of a ciphertext under the key `k`. -/
def encOf (k v : GTerm TSig) : Option (GTerm TSig) :=
  match asEnc S.henc v with
  | some (m, k') => if k' = k then some m else none
  | none => none

/-- The sum of two optional plaintexts, `none` being no ciphertext at all. -/
def oplus : Option (GTerm TSig) → Option (GTerm TSig) → Option (GTerm TSig)
  | none, o => o
  | some a, none => some a
  | some a, some b => some (mulN S.padd S.pzero a b)

/-- The sum of the plaintexts of the list's ciphertexts under the key `k`. -/
def encAt (k : GTerm TSig) : List (GTerm TSig) → Option (GTerm TSig)
  | [] => none
  | v :: vs => oplus S (encOf S k v) (encAt k vs)

/-- **Two lists of factors add up to the same**: the same factors that are no ciphertext, up to
order, and per key the same sum of plaintexts. -/
def DenEq (L L' : List (GTerm TSig)) : Prop :=
  (aliens S L).Perm (aliens S L') ∧ ∀ k, encAt S k L = encAt S k L'

@[simp] theorem oplus_none_left (o : Option (GTerm TSig)) : oplus S none o = o := rfl

@[simp] theorem oplus_none_right (o : Option (GTerm TSig)) : oplus S o none = o := by
  cases o <;> rfl

theorem oplus_comm (o p : Option (GTerm TSig)) : oplus S o p = oplus S p o := by
  cases o <;> cases p <;> simp [oplus, DHMonoid.mulN_comm]

theorem oplus_assoc (o p q : Option (GTerm TSig)) :
    oplus S (oplus S o p) q = oplus S o (oplus S p q) := by
  cases o <;> cases p <;> cases q <;> simp [oplus, DHMonoid.mulN_assoc]

theorem oplus_left_comm (o p q : Option (GTerm TSig)) :
    oplus S o (oplus S p q) = oplus S p (oplus S o q) := by
  rw [← oplus_assoc, oplus_comm S o p, oplus_assoc]

@[simp] theorem encAt_nil (k : GTerm TSig) : encAt S k [] = none := rfl

@[simp] theorem encAt_cons (k v : GTerm TSig) (vs : List (GTerm TSig)) :
    encAt S k (v :: vs) = oplus S (encOf S k v) (encAt S k vs) := rfl

theorem encAt_append (k : GTerm TSig) (L M : List (GTerm TSig)) :
    encAt S k (L ++ M) = oplus S (encAt S k L) (encAt S k M) := by
  induction L with
  | nil => rfl
  | cons v vs ih => simp [ih, oplus_assoc]

theorem encAt_perm (k : GTerm TSig) {L M : List (GTerm TSig)} (hp : L.Perm M) :
    encAt S k L = encAt S k M := by
  induction hp with
  | nil => rfl
  | cons v _ ih => simp [ih]
  | swap x y l => simp [oplus_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp] theorem encOf_henc (k m k' : GTerm TSig) :
    encOf S k (.func S.henc [m, k']) = if k' = k then some m else none := by
  simp [encOf]

theorem encOf_of_none {k v : GTerm TSig} (h : asEnc S.henc v = none) : encOf S k v = none := by
  simp [encOf, h]

/-- A merged ciphertext adds up to the two it merges. -/
theorem encOf_merge {g f h : GTerm TSig} (hm : merge S g f = some h) (k : GTerm TSig) :
    encOf S k h = oplus S (encOf S k g) (encOf S k f) := by
  obtain ⟨m, m', k₀, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  by_cases hk : k₀ = k <;> simp [hk, oplus]

theorem aliens_append (L M : List (GTerm TSig)) : aliens S (L ++ M) = aliens S L ++ aliens S M :=
  List.filter_append _ _

theorem aliens_perm {L M : List (GTerm TSig)} (hp : L.Perm M) : (aliens S L).Perm (aliens S M) :=
  hp.filter _

theorem aliens_cons_enc {m k : GTerm TSig} (L : List (GTerm TSig)) :
    aliens S (.func S.henc [m, k] :: L) = aliens S L := by
  simp [aliens]

namespace DenEq

variable {S}

theorem refl (L : List (GTerm TSig)) : DenEq S L L := ⟨.refl _, fun _ => rfl⟩

theorem symm {L M : List (GTerm TSig)} (h : DenEq S L M) : DenEq S M L :=
  ⟨h.1.symm, fun k => (h.2 k).symm⟩

theorem trans {L M N : List (GTerm TSig)} (h₁ : DenEq S L M) (h₂ : DenEq S M N) : DenEq S L N :=
  ⟨h₁.1.trans h₂.1, fun k => (h₁.2 k).trans (h₂.2 k)⟩

theorem of_perm {L M : List (GTerm TSig)} (hp : L.Perm M) : DenEq S L M :=
  ⟨aliens_perm S hp, fun k => encAt_perm S k hp⟩

theorem append {L L' M M' : List (GTerm TSig)} (h₁ : DenEq S L L') (h₂ : DenEq S M M') :
    DenEq S (L ++ M) (L' ++ M') := by
  refine ⟨?_, fun k => ?_⟩
  · rw [aliens_append, aliens_append]; exact h₁.1.append h₂.1
  · rw [encAt_append, encAt_append, h₁.2 k, h₂.2 k]

end DenEq

/-- **Inserting a factor adds it.** -/
theorem denEq_ins (f : GTerm TSig) (R : List (GTerm TSig)) : DenEq S (ins S f R) (R ++ [f]) := by
  rcases ins_cases S f R with ⟨l₁, g, l₂, h, rfl, -, hm, hi⟩ | ⟨-, hi⟩
  · rw [hi]
    obtain ⟨m, m', k₀, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
    refine ⟨?_, fun k => ?_⟩
    · simp [aliens]
    · simp only [encAt_append, encAt_cons, encAt_nil, oplus_none_right]
      rw [encOf_merge S hm]
      simp only [oplus_assoc]
      rw [oplus_comm S (encOf S k (GTerm.func S.henc [m', k₀])) (encAt S k l₂)]
  · rw [hi]; exact DenEq.refl _

/-- **Inserting a list adds it.** -/
theorem denEq_foldr (R : List (GTerm TSig)) :
    ∀ M : List (GTerm TSig), DenEq S (M.foldr (ins S) R) (R ++ M)
  | [] => by simpa using DenEq.refl R
  | b :: M => by
      rw [List.foldr_cons]
      refine (denEq_ins S b _).trans ?_
      refine (DenEq.append (denEq_foldr R M) (DenEq.refl [b])).trans (DenEq.of_perm ?_)
      rw [List.append_assoc]
      exact List.Perm.append_left R (List.perm_append_comm (l₁ := M) (l₂ := [b]))

/-- Without a ciphertext under `k`, there is no plaintext under it. -/
theorem encAt_of_forall {k : GTerm TSig} :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, encOf S k v = none) → encAt S k L = none
  | [], _ => rfl
  | v :: vs, h => by
      rw [encAt_cons, h v (by simp), encAt_of_forall (fun w hw => h w (by simp [hw]))]
      rfl

theorem encOf_eq_some {k v m : GTerm TSig} (h : encOf S k v = some m) :
    v = .func S.henc [m, k] := by
  unfold encOf at h
  cases hv : asEnc S.henc v with
  | none => rw [hv] at h; cases h
  | some p =>
      obtain ⟨m', k'⟩ := p
      rw [hv] at h
      simp only at h
      split at h
      · next hk => cases h; rw [asEnc_eq_some.mp hv, hk]
      · cases h

/-- In a list without two ciphertexts under one key, a ciphertext is there once exactly when it
is the list's plaintext under its key, and never more. -/
theorem count_enc {m k : GTerm TSig} :
    ∀ {L : List (GTerm TSig)}, NoMerge S L →
      L.count (.func S.henc [m, k]) = if encAt S k L = some m then 1 else 0
  | [], _ => by simp
  | w :: W, hn => by
      unfold NoMerge at hn
      rw [List.pairwise_cons] at hn
      obtain ⟨hw, hW⟩ := hn
      rw [List.count_cons, encAt_cons, count_enc hW]
      cases hwk : encOf S k w with
      | none =>
          have hne : w ≠ .func S.henc [m, k] := by
            rintro rfl; simp at hwk
          by_cases he : encAt S k W = some m <;> simp [he, hne]
      | some mw =>
          have hw' := encOf_eq_some S hwk
          subst hw'
          have hnone : encAt S k W = none := by
            refine encAt_of_forall S fun v hv => ?_
            cases hv' : encOf S k v with
            | none => rfl
            | some mv =>
                exact absurd ⟨mw, mv, k, rfl, encOf_eq_some S hv'⟩ (hw v hv)
          rw [hnone]
          by_cases hm : mw = m
          · subst hm; simp [oplus]
          · have hm' : (GTerm.func S.henc [mw, k] == GTerm.func S.henc [m, k]) = false := by
              simp [hm]
            simp [oplus, hm, hm']

/-- **A sorted list without two ciphertexts under one key is determined by what it adds up
to.** -/
theorem eq_of_denEq {L L' : List (GTerm TSig)} (hs : Sorted L) (hs' : Sorted L')
    (hn : NoMerge S L) (hn' : NoMerge S L') (h : DenEq S L L') : L = L' := by
  refine sorted_eq_of_perm hs hs' (List.perm_iff_count.mpr fun v => ?_)
  cases hv : asEnc S.henc v with
  | none =>
      have hp : (fun v => (asEnc S.henc v).isNone) v = true := by simp [hv]
      have := h.1.count_eq v
      simp only [aliens] at this
      rwa [List.count_filter (p := fun v => (asEnc S.henc v).isNone) hp,
        List.count_filter (p := fun v => (asEnc S.henc v).isNone) hp] at this
  | some p =>
      obtain ⟨m, k⟩ := p
      rw [asEnc_eq_some.mp hv, count_enc S hn, count_enc S hn', h.2 k]

end Den

/-! ## Canonical terms -/

section Canonical

variable (S : Symbols TSig)

theorem canon_hunit : Canon (top S) (.func S.hunit []) := canon_func.mpr ⟨by simp, rfl⟩

theorem canon_pzero : Canon (top S) (.func S.pzero []) := canon_func.mpr ⟨by simp, rfl⟩

/-- A ciphertext is a factor of a sum, an atom at `hadd`. -/
theorem isAtom_henc (m k : GTerm TSig) : ACU.IsAtom S.hadd S.hunit (.func S.henc [m, k]) :=
  ACU.isAtom_func (fun h => S.henc_ne_hadd h.1) (fun h => S.henc_ne_hunit h.1)

/-- A canonical `padd` node is the sum `mulN` computes. -/
theorem padd_eq_mulN {a b : GTerm TSig} (h : Canon (top S) (.func S.padd [a, b])) :
    GTerm.func S.padd [a, b] = mulN S.padd S.pzero a b := by
  rw [← top_padd S a b]; exact (canon_func.mp h).2.symm

/-- A canonical `hadd` node is the sum `haddTop` computes. -/
theorem hadd_eq_haddTop {a b : GTerm TSig} (h : Canon (top S) (.func S.hadd [a, b])) :
    GTerm.func S.hadd [a, b] = haddTop S a b := by
  rw [← top_hadd S a b]; exact (canon_func.mp h).2.symm

/-! ### The plaintext layer -/

/-- **The plaintext invariant**: a canonical term's atoms at `padd` are sorted and canonical. -/
theorem canon_xflat_padd : ∀ t : GTerm TSig, Canon (top S) t →
    Sorted (xflat S.padd S.pzero t) ∧ ∀ v ∈ xflat S.padd S.pzero t, Canon (top S) v := by
  intro t
  induction t using ACU.atomInduction (op := S.padd) (u := S.pzero) with
  | fresh n => intro h; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]
               exact ⟨by simp [Sorted], by simp⟩
  | const s => intro h; rw [ACU.xflat_atom (ACU.isAtom_const s)]
               exact ⟨by simp [Sorted], by simp⟩
  | unit => intro _; rw [ACU.xflat_unit]; exact ⟨sorted_nil, by simp⟩
  | other f args _ hat =>
      intro h; rw [ACU.xflat_atom hat]
      exact ⟨by simp [Sorted], by simpa using h⟩
  | app a b iha ihb =>
      intro h
      have ha := iha (canon_args h a (by simp))
      have hb := ihb (canon_args h b (by simp))
      rw [padd_eq_mulN S h, DHMonoid.xflat_mulN]
      refine ⟨insertAll_sorted _ sorted_nil, fun v hv => ?_⟩
      rcases mem_insertAll.mp hv with h' | h'
      · rcases List.mem_append.mp h' with h'' | h''
        · exact ha.2 v h''
        · exact hb.2 v h''
      · simp at h'

/-- A canonical term is the encoding of its atoms at `padd`. -/
theorem encode_xflat_padd : ∀ t : GTerm TSig, Canon (top S) t →
    encode S.padd S.pzero (xflat S.padd S.pzero t) = t := by
  intro t
  induction t using ACU.atomInduction (op := S.padd) (u := S.pzero) with
  | fresh n => intro _; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]; rfl
  | const s => intro _; rw [ACU.xflat_atom (ACU.isAtom_const s)]; rfl
  | unit => intro _; rw [ACU.xflat_unit]; rfl
  | other f args _ hat => intro _; rw [ACU.xflat_atom hat]; rfl
  | app a b _ _ => intro h; rw [padd_eq_mulN S h, DHMonoid.encode_xflat_mulN]

/-- The encoding of a sorted list of canonical atoms at `padd` is canonical. -/
theorem canon_encode_padd : ∀ {l : List (GTerm TSig)}, Sorted l →
    (∀ v ∈ l, Canon (top S) v ∧ ACU.IsAtom S.padd S.pzero v) →
      Canon (top S) (encode S.padd S.pzero l)
  | [], _, _ => canon_pzero S
  | c :: cs, hs, hl => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon (top S) v ∧ ACU.IsAtom S.padd S.pzero v) →
          Canon (top S) (Spine.rebuild S.padd c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hm' : ∀ v ∈ c :: m, Canon (top S) v ∧ ACU.IsAtom S.padd S.pzero v :=
              fun v hv => hm v (by simp at hv ⊢; tauto)
            have hca := hm a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨fun q hq => ?_, ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact ih hs'.1 hm'
              · rw [List.mem_singleton.mp hq]; exact hca.1
            · rw [top_padd]
              unfold mulN
              have hx : xflat S.padd S.pzero (Spine.rebuild S.padd c m) = c :: m :=
                ACU.xflat_encode (l := c :: m) (fun v hv => (hm' v hv).2)
              rw [hx, ACU.xflat_atom hca.2, List.cons_append, insertAll_of_sorted hs,
                ← Spine.rebuild_append_one]
              rfl
      exact key cs hs hl

/-- Sums of canonical plaintexts are canonical. -/
theorem canon_mulN {a b : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b) :
    Canon (top S) (mulN S.padd S.pzero a b) := by
  refine canon_encode_padd S (insertAll_sorted _ sorted_nil) fun v hv => ?_
  have hv' : v ∈ xflat S.padd S.pzero a ++ xflat S.padd S.pzero b := by
    rcases mem_insertAll.mp hv with h | h
    · exact h
    · simp at h
  rcases List.mem_append.mp hv' with h | h
  · exact ⟨(canon_xflat_padd S a ha).2 v h, ACU.isAtom_of_mem_xflat h⟩
  · exact ⟨(canon_xflat_padd S b hb).2 v h, ACU.isAtom_of_mem_xflat h⟩

/-! ### The ciphertext layer -/

/-- A ciphertext over canonical terms is canonical. -/
theorem canon_henc {m k : GTerm TSig} (hm : Canon (top S) m) (hk : Canon (top S) k) :
    Canon (top S) (.func S.henc [m, k]) := by
  rw [canon_func]
  refine ⟨fun a ha => ?_, top_henc S _⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact hm
  · exact hk

/-- Merging keeps canonical terms canonical. -/
theorem canon_merge {g f h : GTerm TSig} (hg : Canon (top S) g) (hf : Canon (top S) f)
    (hm : merge S g f = some h) : Canon (top S) h := by
  obtain ⟨m, m', k, rfl, rfl, rfl⟩ := (merge_eq_some S).mp hm
  exact canon_henc S (canon_mulN S (canon_args hg m (by simp)) (canon_args hf m' (by simp)))
    (canon_args hg k (by simp))

/-- Merging keeps factors atoms. -/
theorem atom_merge {g f h : GTerm TSig} (hm : merge S g f = some h) :
    ACU.IsAtom S.hadd S.hunit h := by
  obtain ⟨m, m', k, -, -, rfl⟩ := (merge_eq_some S).mp hm
  exact isAtom_henc S _ _

/-- The factors of a sum: the sorted insertion of the factors of the second argument into those
of the first. -/
theorem xflat_haddTop (a b : GTerm TSig) :
    xflat S.hadd S.hunit (haddTop S a b) =
      insertAll ((xflat S.hadd S.hunit b).foldr (ins S) (xflat S.hadd S.hunit a)) [] := by
  refine ACU.xflat_encode fun v hv => ?_
  rcases mem_insertAll.mp hv with h | h
  · exact forall_foldr_ins S (P := ACU.IsAtom S.hadd S.hunit)
      (fun _ _ _ _ _ hm => atom_merge S hm) (fun _ hw => ACU.isAtom_of_mem_xflat hw)
      (fun _ hw => ACU.isAtom_of_mem_xflat hw) v h
  · simp at h

theorem encode_xflat_haddTop (a b : GTerm TSig) :
    encode S.hadd S.hunit (xflat S.hadd S.hunit (haddTop S a b)) = haddTop S a b := by
  rw [xflat_haddTop]; rfl

/-- **The ciphertext invariant**: a canonical term's factors at `hadd` are sorted and canonical,
and no two ciphertexts among them share a key. -/
theorem canon_xflat_hadd : ∀ t : GTerm TSig, Canon (top S) t →
    Sorted (xflat S.hadd S.hunit t) ∧ (∀ v ∈ xflat S.hadd S.hunit t, Canon (top S) v) ∧
      NoMerge S (xflat S.hadd S.hunit t) := by
  intro t
  induction t using ACU.atomInduction (op := S.hadd) (u := S.hunit) with
  | fresh n => intro h; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]
               exact ⟨by simp [Sorted], by simp, by simp [NoMerge]⟩
  | const s => intro h; rw [ACU.xflat_atom (ACU.isAtom_const s)]
               exact ⟨by simp [Sorted], by simp, by simp [NoMerge]⟩
  | unit => intro _; rw [ACU.xflat_unit]; exact ⟨sorted_nil, by simp, by simp [NoMerge]⟩
  | other f args _ hat =>
      intro h; rw [ACU.xflat_atom hat]
      exact ⟨by simp [Sorted], by simpa using h, by simp [NoMerge]⟩
  | app a b iha ihb =>
      intro h
      have ha := iha (canon_args h a (by simp))
      have hb := ihb (canon_args h b (by simp))
      rw [hadd_eq_haddTop S h, xflat_haddTop]
      refine ⟨insertAll_sorted _ sorted_nil, fun v hv => ?_,
        noMerge_perm S (perm_insertAll_nil _).symm (noMerge_foldr S ha.2.2 _)⟩
      rcases mem_insertAll.mp hv with h' | h'
      · exact forall_foldr_ins S (P := Canon (top S))
          (fun _ _ _ hg hf hm => canon_merge S hg hf hm) ha.2.1 hb.2.1 v h'
      · simp at h'

/-- A canonical term is the encoding of its factors at `hadd`. -/
theorem encode_xflat_hadd : ∀ t : GTerm TSig, Canon (top S) t →
    encode S.hadd S.hunit (xflat S.hadd S.hunit t) = t := by
  intro t
  induction t using ACU.atomInduction (op := S.hadd) (u := S.hunit) with
  | fresh n => intro _; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]; rfl
  | const s => intro _; rw [ACU.xflat_atom (ACU.isAtom_const s)]; rfl
  | unit => intro _; rw [ACU.xflat_unit]; rfl
  | other f args _ hat => intro _; rw [ACU.xflat_atom hat]; rfl
  | app a b _ _ => intro h; rw [hadd_eq_haddTop S h, encode_xflat_haddTop]

/-- The encoding of a sorted list of canonical factors without two ciphertexts under one key is
canonical. -/
theorem canon_encode_hadd : ∀ {l : List (GTerm TSig)}, Sorted l →
    (∀ v ∈ l, Canon (top S) v ∧ ACU.IsAtom S.hadd S.hunit v) → NoMerge S l →
      Canon (top S) (encode S.hadd S.hunit l)
  | [], _, _, _ => canon_hunit S
  | c :: cs, hs, hl, hn => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon (top S) v ∧ ACU.IsAtom S.hadd S.hunit v) → NoMerge S (c :: m) →
          Canon (top S) (Spine.rebuild S.hadd c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm _; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm hn
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hm' : ∀ v ∈ c :: m, Canon (top S) v ∧ ACU.IsAtom S.hadd S.hunit v :=
              fun v hv => hm v (by simp at hv ⊢; tauto)
            have hn' : NoMerge S (c :: m) ∧ ∀ u ∈ c :: m, ¬ SameKey S u a := by
              have := hn
              unfold NoMerge at this ⊢
              rw [← List.cons_append, List.pairwise_append] at this
              exact ⟨this.1, fun u hu => this.2.2 u hu a (by simp)⟩
            have hca := hm a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨fun q hq => ?_, ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact ih hs'.1 hm' hn'.1
              · rw [List.mem_singleton.mp hq]; exact hca.1
            · rw [top_hadd]
              unfold haddTop
              have hx : xflat S.hadd S.hunit (Spine.rebuild S.hadd c m) = c :: m :=
                ACU.xflat_encode (l := c :: m) (fun v hv => (hm' v hv).2)
              rw [hx, ACU.xflat_atom hca.2, List.foldr_cons, List.foldr_nil,
                ins_of_forall S hn'.2, List.cons_append, insertAll_of_sorted hs,
                ← Spine.rebuild_append_one]
              rfl
      exact key cs hs hl hn

/-- Sums of canonical ciphertexts are canonical. -/
theorem canon_haddTop {a b : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b) :
    Canon (top S) (haddTop S a b) := by
  have hxa := canon_xflat_hadd S a ha
  have hxb := canon_xflat_hadd S b hb
  refine canon_encode_hadd S (insertAll_sorted _ sorted_nil) (fun v hv => ?_)
    (noMerge_perm S (perm_insertAll_nil _).symm (noMerge_foldr S hxa.2.2 _))
  rcases mem_insertAll.mp hv with h | h
  · exact forall_foldr_ins S (P := fun v => Canon (top S) v ∧ ACU.IsAtom S.hadd S.hunit v)
      (fun _ _ _ hg hf hm => ⟨canon_merge S hg.1 hf.1 hm, atom_merge S hm⟩)
      (fun w hw => ⟨hxa.2.1 w hw, ACU.isAtom_of_mem_xflat hw⟩)
      (fun w hw => ⟨hxb.2.1 w hw, ACU.isAtom_of_mem_xflat hw⟩) v h
  · simp at h

/-! ### Decryption -/

/-- Decryption of `henc(m, pk(s))` with `s`. -/
@[simp] theorem hdecTop_henc (m s : GTerm TSig) :
    hdecTop S (.func S.henc [m, .func S.pk [s]]) s = m := by
  simp [hdecTop]

/-- Decryption is `m` for `henc(m, pk(s))`, and stuck otherwise. -/
theorem hdecTop_cases (c s : GTerm TSig) :
    (∃ m, c = .func S.henc [m, .func S.pk [s]] ∧ hdecTop S c s = m) ∨
      ((∀ m, c ≠ .func S.henc [m, .func S.pk [s]]) ∧ hdecTop S c s = .func S.hdec [c, s]) := by
  unfold hdecTop
  cases hc : asEnc S.henc c with
  | none =>
      refine Or.inr ⟨fun m hm => ?_, rfl⟩
      rw [hm] at hc; simp at hc
  | some p =>
      obtain ⟨m, k⟩ := p
      have hc' := asEnc_eq_some.mp hc
      simp only
      split
      · next hk => exact Or.inl ⟨m, by rw [hc', hk], rfl⟩
      · next hk =>
          refine Or.inr ⟨fun m' hm => ?_, rfl⟩
          rw [hc'] at hm
          simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at hm
          exact hk hm.2

theorem canon_hdecTop {c s : GTerm TSig} (hc : Canon (top S) c) (hs : Canon (top S) s) :
    Canon (top S) (hdecTop S c s) := by
  rcases hdecTop_cases S c s with ⟨m, rfl, he⟩ | ⟨-, he⟩
  · rw [he]; exact canon_args hc m (by simp)
  · rw [he, canon_func]
    refine ⟨fun a ha => ?_, by rw [top_hdec, he]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hc
    · exact hs

/-! ### The constructor -/

/-- **`top` maps canonical arguments to canonical results.** -/
theorem top_topCanon : TopCanon (top S) := by
  intro f args hargs
  rw [canonList_iff] at hargs
  by_cases h : (f = S.padd ∨ f = S.hadd ∨ f = S.hdec) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h
    match args, hl, hargs with
    | [a, b], _, hargs =>
        have ha := hargs a (by simp)
        have hb := hargs b (by simp)
        rcases hf with rfl | rfl | rfl
        · rw [top_padd]; exact canon_mulN S ha hb
        · rw [top_hadd]; exact canon_haddTop S ha hb
        · rw [top_hdec]; exact canon_hdecTop S ha hb
  · rw [top_id S f args h, canon_func]
    exact ⟨hargs, top_id S f args h⟩

/-- Every normal form is canonical. -/
theorem canon_heNorm (t : GTerm TSig) : Canon (top S) (heNorm S t) :=
  canon_norm (top_topCanon S) t

/-- **The subterm law**: a subterm of a normal form is a normal form. -/
theorem top_subtermNormal : SubtermNormal (norm (top S)) :=
  fun _ _ ht hsub => isNormalized_of_subterm (top_topCanon S) hsub ht

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) :=
  output_normal_of_topCanon (top_topCanon S)

end Canonical

end Tamalean.Examples.HEncMonoid.HEnc
