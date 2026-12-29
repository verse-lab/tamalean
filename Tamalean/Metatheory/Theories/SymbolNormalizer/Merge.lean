module

public import Tamalean.Engine.Theory.SymbolNormalizer
public import Tamalean.Metatheory.Theories.ACU
public import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
public import Tamalean.Metatheory.Theory.Canon
public import Tamalean.Metatheory.Theory.LayerAtomsSound

/-!
# The sum at an AC symbol with a merge

`Merge.sum op u` for a merge `M` whose laws hold (`MergeLaws`) on the atoms it is used on (`Q`,
normal ones): two atoms with one key merge into one atom with that key, or cancel; merging is
commutative and associative; and a merge follows the equations and keeps the atoms of the two
atoms.

* **The atoms of a sum** (`Merge.ins`, `NoMerge`): inserting an atom merges it into the first
  atom with its key, or appends it (`ins_cases`); a list without two atoms of one key keeps that
  property (`noMerge_ins`).
* **What a list of atoms adds up to** (`DenEq`): its atoms without a key, up to order, and per key
  the merge of its atoms with that key (`encAt`).  Inserting an atom adds it (`denEq_ins`), and a
  sorted list without two atoms of one key is determined by what it adds up to (`eq_of_denEq`).
* **Canonical sums**: for a constructor that is the sum at `op`, canonical terms have sorted atoms
  at `op`, none two of one key (`canon_xflat`), and sums of canonical terms are canonical
  (`canon_sum`), commutative and associative (`sum_comm`, `sum_swap`), with the unit `u`
  (`sum_unit`).
* **Equal modulo the equations** (`eq_sum`) and **local** (`layerAtoms_sum`).

The sum without a merge is the DH monoid's `mulN` (`mulN_eq_sum`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Engine.Normalization
  Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} (M : Merge TSig)

/-! ## Merging -/

/-- `g` and `f` have one key. -/
def Mergeable (g f : GTerm TSig) : Prop := ∃ k, M.key g = some k ∧ M.key f = some k

/-- The merge of two values under one key, `none` being no atom at all. -/
def oplus : Option (GTerm TSig) → Option (GTerm TSig) → Option (GTerm TSig)
  | none, o => o
  | some a, none => some a
  | some a, some b => M.combine a b

/-- **What a merge must satisfy**, at the AC symbol `op` with unit `u`, for the equations `E`, the
layer `inT` of the theory's symbols, and the atoms `Q` it is used on. -/
structure MergeLaws (E : Equations TSig) (op u : TSig.FunSym) (inT : TSig.FunSym → Bool)
    (Q : GTerm TSig → Prop) : Prop where
  /-- two atoms with one key equal their merge (the unit when they cancel) -/
  equal : ∀ g f, Mergeable M g f →
    EquationalEq E (.func op [g, f]) ((M.combine g f).getD (.func u []))
  /-- a merge of two atoms of `Q` is one -/
  closed : ∀ g f h, Q g → Q f → Mergeable M g f → M.combine g f = some h → Q h
  /-- a merge has the key of the atoms it merges -/
  key_combine : ∀ g f h k, Q g → Q f → M.key g = some k → M.key f = some k →
    M.combine g f = some h → M.key h = some k
  /-- merging is commutative -/
  comm : ∀ g f, Q g → Q f → Mergeable M g f → M.combine g f = M.combine f g
  /-- merging is associative -/
  assoc : ∀ a b c k, Q a → Q b → Q c → M.key a = some k → M.key b = some k → M.key c = some k →
    oplus M (M.combine a b) (some c) = oplus M (some a) (M.combine b c)
  /-- a merge is an atom of `op` -/
  atom : ∀ g f h, Q g → Q f → Mergeable M g f → M.combine g f = some h → ACU.IsAtom op u h
  /-- every layer atom of a merge is a layer atom of one of the two it merges -/
  layer : ∀ g f h, Mergeable M g f → M.combine g f = some h →
    ∀ v ∈ layerAtoms inT h, v ∈ layerAtoms inT g ∨ v ∈ layerAtoms inT f

variable {M}

theorem mergeable_iff {g f : GTerm TSig} : M.mergeable g f = true ↔ Mergeable M g f := by
  unfold Merge.mergeable Mergeable
  cases hg : M.key g with
  | none => simp
  | some k => simp

theorem not_mergeable_iff {g f : GTerm TSig} : M.mergeable g f = false ↔ ¬ Mergeable M g f := by
  rw [← mergeable_iff]; simp

theorem mergeable_comm {g f : GTerm TSig} : Mergeable M g f ↔ Mergeable M f g := by
  constructor <;> rintro ⟨k, h₁, h₂⟩ <;> exact ⟨k, h₂, h₁⟩

/-! ## Inserting an atom -/

section Ins

/-- **Inserting an atom** merges it into the first atom with its key, or appends it. -/
theorem ins_cases (f : GTerm TSig) : ∀ R : List (GTerm TSig),
    (∃ l₁ g l₂, R = l₁ ++ g :: l₂ ∧ (∀ v ∈ l₁, ¬ Mergeable M v f) ∧ Mergeable M g f ∧
        M.ins f R = l₁ ++ (M.combine g f).toList ++ l₂) ∨
      ((∀ v ∈ R, ¬ Mergeable M v f) ∧ M.ins f R = R ++ [f])
  | [] => Or.inr ⟨by simp, rfl⟩
  | g :: gs => by
      cases hm : M.mergeable g f with
      | true =>
          refine Or.inl ⟨[], g, gs, rfl, by simp, mergeable_iff.mp hm, ?_⟩
          simp only [Merge.ins, hm, ite_true, List.nil_append]
          cases M.combine g f <;> rfl
      | false =>
          have hg := not_mergeable_iff.mp hm
          rcases ins_cases f gs with ⟨l₁, g', l₂, rfl, hl, hm', hi⟩ | ⟨hl, hi⟩
          · refine Or.inl ⟨g :: l₁, g', l₂, rfl, ?_, hm', ?_⟩
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hv
              · exact hg
              · exact hl v hv
            · simp only [Merge.ins, hm, Bool.false_eq_true, ite_false, hi, List.cons_append]
          · refine Or.inr ⟨?_, by simp [Merge.ins, hm, hi]⟩
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact hg
            · exact hl v hv

theorem ins_of_forall {f : GTerm TSig} {R : List (GTerm TSig)}
    (h : ∀ v ∈ R, ¬ Mergeable M v f) : M.ins f R = R ++ [f] := by
  rcases ins_cases f R with ⟨l₁, g, l₂, rfl, -, hm, -⟩ | ⟨-, hi⟩
  · exact absurd hm (h g (by simp))
  · exact hi

variable (M) in
/-- No two atoms of the list have one key. -/
def NoMerge (L : List (GTerm TSig)) : Prop := L.Pairwise fun a b => ¬ Mergeable M a b

theorem noMerge_perm {L L' : List (GTerm TSig)} (hp : L.Perm L') (h : NoMerge M L) :
    NoMerge M L' :=
  (hp.pairwise_iff fun hab hba => hab (mergeable_comm.mp hba)).mp h

variable {E : Equations TSig} {op u : TSig.FunSym} {inT : TSig.FunSym → Bool}
  {Q : GTerm TSig → Prop}

/-- A merge merges with what the first atom merges with. -/
theorem mergeable_combine (hM : MergeLaws M E op u inT Q) {g f h v : GTerm TSig} (hgQ : Q g)
    (hfQ : Q f) (hgf : Mergeable M g f) (hc : M.combine g f = some h) :
    Mergeable M h v ↔ Mergeable M g v := by
  obtain ⟨k, hg, hf⟩ := hgf
  have hh := hM.key_combine g f h k hgQ hfQ hg hf hc
  unfold Mergeable
  rw [hh, hg]

/-- **Inserting keeps a list without two atoms of one key so.** -/
theorem noMerge_ins (hM : MergeLaws M E op u inT Q) {f : GTerm TSig} (hf : Q f)
    {R : List (GTerm TSig)} (hRQ : ∀ v ∈ R, Q v) (hR : NoMerge M R) : NoMerge M (M.ins f R) := by
  rcases ins_cases f R with ⟨l₁, g, l₂, rfl, -, hm, hi⟩ | ⟨hl, hi⟩
  · rw [hi]
    have hmc : ∀ {h v}, M.combine g f = some h → (Mergeable M h v ↔ Mergeable M g v) :=
      fun hc => mergeable_combine hM (hRQ g (by simp)) hf hm hc
    unfold NoMerge at hR ⊢
    rw [List.pairwise_append, List.pairwise_cons] at hR
    obtain ⟨h₁, ⟨hg, h₂⟩, h₃⟩ := hR
    cases hc : M.combine g f with
    | none =>
        simp only [Option.toList_none, List.append_nil]
        exact List.pairwise_append.mpr ⟨h₁, h₂, fun a ha b hb => h₃ a ha b (by simp [hb])⟩
    | some h =>
        simp only [Option.toList_some, List.append_assoc, List.singleton_append]
        refine List.pairwise_append.mpr ⟨h₁, List.pairwise_cons.mpr ⟨fun b hb hs =>
          hg b hb ((hmc hc).mp hs), h₂⟩, ?_⟩
        intro a ha b hb hs
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h₃ a ha g (by simp)
            (mergeable_comm.mpr ((hmc hc).mp (mergeable_comm.mp hs)))
        · exact h₃ a ha b (by simp [hb]) hs
  · rw [hi]
    unfold NoMerge at hR ⊢
    rw [List.pairwise_append]
    exact ⟨hR, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact hl a ha⟩


/-- Inserting atoms none two of which merge keeps them all. -/
theorem foldr_ins_perm : ∀ {L : List (GTerm TSig)}, NoMerge M L → (L.foldr M.ins []).Perm L
  | [], _ => .nil
  | b :: L, hn => by
      unfold NoMerge at hn
      rw [List.pairwise_cons] at hn
      have ih := foldr_ins_perm hn.2
      rw [List.foldr_cons, ins_of_forall fun v hv h => hn.1 v (ih.mem_iff.mp hv)
        (mergeable_comm.mp h)]
      exact (ih.append_right [b]).trans (List.perm_append_singleton b L)

/-- A property of atoms that merging keeps holds of every atom of an insertion. -/
theorem forall_ins {P : GTerm TSig → Prop}
    (hmerge : ∀ g f h, P g → P f → Mergeable M g f → M.combine g f = some h → P h)
    {f : GTerm TSig} (hf : P f) {R : List (GTerm TSig)} (hR : ∀ v ∈ R, P v) :
    ∀ v ∈ M.ins f R, P v := by
  rcases ins_cases f R with ⟨l₁, g, l₂, rfl, -, hm, hi⟩ | ⟨-, hi⟩
  · rw [hi]
    intro v hv
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hR v (by simp [hv])
    · cases hc : M.combine g f with
      | none => rw [hc] at hv; cases hv
      | some h =>
          rw [hc, Option.mem_toList] at hv
          cases hv
          exact hmerge g f _ (hR g (by simp)) hf hm hc
    · exact hR v (by simp [hv])
  · rw [hi]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hR v hv
    · rw [List.mem_singleton.mp hv]; exact hf

theorem forall_foldr_ins {P : GTerm TSig → Prop}
    (hmerge : ∀ g f h, P g → P f → Mergeable M g f → M.combine g f = some h → P h)
    {R : List (GTerm TSig)} (hR : ∀ v ∈ R, P v) : ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, P v) →
      ∀ v ∈ L.foldr M.ins R, P v
  | [], _ => hR
  | b :: L, hL => by
      rw [List.foldr_cons]
      exact forall_ins hmerge (hL b (by simp))
        (forall_foldr_ins hmerge hR (fun w hw => hL w (by simp [hw])))

/-- **Inserting atoms whose merges are marked**: when no atom of the result is marked, nothing
merged, and the result has an atom for each one inserted. -/
theorem length_foldr_ins_of_marked {P Mk : GTerm TSig → Prop}
    (hmk : ∀ g f, P g → P f → Mergeable M g f → ∃ h, M.combine g f = some h ∧ Mk h)
    (hP : ∀ g f h, P g → P f → Mergeable M g f → M.combine g f = some h → P h)
    {R : List (GTerm TSig)} (hR : ∀ v ∈ R, P v) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, P v) → (∀ v ∈ L.foldr M.ins R, ¬ Mk v) →
      (L.foldr M.ins R).length = R.length + L.length
  | [], _, _ => rfl
  | b :: L, hL, hoff => by
      rw [List.foldr_cons] at hoff ⊢
      have hR' := forall_foldr_ins (P := P) hP hR (L := L) fun w hw => hL w (by simp [hw])
      rcases ins_cases (M := M) b (L.foldr M.ins R) with ⟨l₁, g, l₂, hRe, -, hm, hi⟩ | ⟨-, hi⟩
      · exfalso
        obtain ⟨h, hc, hh⟩ := hmk g b (hR' g (by rw [hRe]; simp)) (hL b (by simp)) hm
        exact hoff h (by rw [hi, hc]; simp) hh
      · rw [hi] at hoff ⊢
        have ih := length_foldr_ins_of_marked hmk hP hR (L := L) (fun w hw => hL w (by simp [hw]))
          (fun v hv => hoff v (List.mem_append_left _ hv))
        simp [ih, Nat.add_assoc]

/-- The atoms of `Q` stay atoms of `Q` when inserted. -/
theorem forall_foldr_ins_Q (hM : MergeLaws M E op u inT Q) {R : List (GTerm TSig)}
    (hR : ∀ v ∈ R, Q v) {L : List (GTerm TSig)} (hL : ∀ v ∈ L, Q v) :
    ∀ v ∈ L.foldr M.ins R, Q v :=
  forall_foldr_ins (fun g f _ hg hf hm hc => hM.closed g f _ hg hf hm hc) hR hL

theorem noMerge_foldr (hM : MergeLaws M E op u inT Q) {R : List (GTerm TSig)}
    (hRQ : ∀ v ∈ R, Q v) (hR : NoMerge M R) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v) → NoMerge M (L.foldr M.ins R)
  | [], _ => hR
  | b :: L, hL => by
      rw [List.foldr_cons]
      exact noMerge_ins hM (hL b (by simp))
        (forall_foldr_ins_Q hM hRQ fun w hw => hL w (by simp [hw]))
        (noMerge_foldr hM hRQ hR fun w hw => hL w (by simp [hw]))

end Ins

/-! ## What a list of atoms adds up to -/

section Den

variable (M) in
/-- `v` itself if it has the key `k`. -/
def valAt (k : List (GTerm TSig)) (v : GTerm TSig) : Option (GTerm TSig) :=
  if M.key v = some k then some v else none

variable (M) in
/-- The merge of the list's atoms with the key `k`. -/
def encAt (k : List (GTerm TSig)) : List (GTerm TSig) → Option (GTerm TSig)
  | [] => none
  | v :: vs => oplus M (valAt M k v) (encAt k vs)

variable (M) in
/-- The atoms without a key. -/
def aliens (L : List (GTerm TSig)) : List (GTerm TSig) := L.filter fun v => (M.key v).isNone

variable (M) in
/-- **Two lists of atoms add up to the same**: the same atoms without a key, up to order, and per
key the same merge. -/
def DenEq (L L' : List (GTerm TSig)) : Prop :=
  (aliens M L).Perm (aliens M L') ∧ ∀ k, encAt M k L = encAt M k L'

variable {E : Equations TSig} {op u : TSig.FunSym} {inT : TSig.FunSym → Bool}
  {Q : GTerm TSig → Prop} (hM : MergeLaws M E op u inT Q)

variable (M Q) in
/-- A value of `Q` with the key `k`, or none. -/
def KeyVal (k : List (GTerm TSig)) (o : Option (GTerm TSig)) : Prop :=
  ∀ v, o = some v → M.key v = some k ∧ Q v

@[simp] theorem oplus_none_left (o : Option (GTerm TSig)) : oplus M none o = o := rfl

@[simp] theorem oplus_none_right (o : Option (GTerm TSig)) : oplus M o none = o := by
  cases o <;> rfl

include hM in
theorem keyVal_oplus {k : List (GTerm TSig)} {o p : Option (GTerm TSig)} (ho : KeyVal M Q k o)
    (hp : KeyVal M Q k p) : KeyVal M Q k (oplus M o p) := by
  match o, p with
  | none, _ => exact hp
  | some a, none => exact ho
  | some a, some b =>
      intro v hv
      have ha := ho a rfl
      have hb := hp b rfl
      exact ⟨hM.key_combine a b v k ha.2 hb.2 ha.1 hb.1 hv,
        hM.closed a b v ha.2 hb.2 ⟨k, ha.1, hb.1⟩ hv⟩

theorem keyVal_valAt (k : List (GTerm TSig)) {v : GTerm TSig} (hv : Q v) :
    KeyVal M Q k (valAt M k v) := by
  intro w hw
  unfold valAt at hw
  split at hw
  · next h => cases hw; exact ⟨h, hv⟩
  · cases hw

include hM in
theorem keyVal_encAt (k : List (GTerm TSig)) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v) → KeyVal M Q k (encAt M k L)
  | [], _ => fun _ h => by cases h
  | v :: vs, hL => keyVal_oplus hM (keyVal_valAt k (hL v (by simp)))
      (keyVal_encAt k fun w hw => hL w (by simp [hw]))

include hM in
theorem oplus_comm {k : List (GTerm TSig)} {o p : Option (GTerm TSig)} (ho : KeyVal M Q k o)
    (hp : KeyVal M Q k p) : oplus M o p = oplus M p o := by
  match o, p with
  | none, _ => simp
  | some a, none => rfl
  | some a, some b =>
      exact hM.comm a b (ho a rfl).2 (hp b rfl).2 ⟨k, (ho a rfl).1, (hp b rfl).1⟩

include hM in
theorem oplus_assoc {k : List (GTerm TSig)} {o p q : Option (GTerm TSig)} (ho : KeyVal M Q k o)
    (hp : KeyVal M Q k p) (hq : KeyVal M Q k q) :
    oplus M (oplus M o p) q = oplus M o (oplus M p q) := by
  match o, p, q with
  | none, _, _ => rfl
  | some a, none, _ => rfl
  | some a, some b, none => simp
  | some a, some b, some c =>
      exact hM.assoc a b c k (ho a rfl).2 (hp b rfl).2 (hq c rfl).2 (ho a rfl).1 (hp b rfl).1
        (hq c rfl).1

include hM in
theorem oplus_left_comm {k : List (GTerm TSig)} {o p q : Option (GTerm TSig)} (ho : KeyVal M Q k o)
    (hp : KeyVal M Q k p) (hq : KeyVal M Q k q) :
    oplus M o (oplus M p q) = oplus M p (oplus M o q) := by
  rw [← oplus_assoc hM ho hp hq, oplus_comm hM ho hp, oplus_assoc hM hp ho hq]

@[simp] theorem encAt_nil (k : List (GTerm TSig)) : encAt M k [] = none := rfl

@[simp] theorem encAt_cons (k : List (GTerm TSig)) (v : GTerm TSig) (vs : List (GTerm TSig)) :
    encAt M k (v :: vs) = oplus M (valAt M k v) (encAt M k vs) := rfl

include hM in
theorem encAt_append (k : List (GTerm TSig)) {L L' : List (GTerm TSig)} (hL : ∀ v ∈ L, Q v)
    (hL' : ∀ v ∈ L', Q v) : encAt M k (L ++ L') = oplus M (encAt M k L) (encAt M k L') := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
      have hvs : ∀ w ∈ vs, Q w := fun w hw => hL w (by simp [hw])
      rw [List.cons_append, encAt_cons, ih hvs, encAt_cons,
        oplus_assoc hM (keyVal_valAt k (hL v (by simp))) (keyVal_encAt hM k hvs)
          (keyVal_encAt hM k hL')]

include hM in
theorem encAt_perm (k : List (GTerm TSig)) {L L' : List (GTerm TSig)} (hp : L.Perm L')
    (hL : ∀ v ∈ L, Q v) : encAt M k L = encAt M k L' := by
  induction hp with
  | nil => rfl
  | cons v _ ih => rw [encAt_cons, encAt_cons, ih fun w hw => hL w (by simp [hw])]
  | swap x y l =>
      simp only [encAt_cons]
      exact oplus_left_comm hM (keyVal_valAt k (hL y (by simp)))
        (keyVal_valAt k (hL x (by simp))) (keyVal_encAt hM k fun w hw => hL w (by simp [hw]))
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hL).trans (ih₂ fun w hw => hL w (h₁.mem_iff.mpr hw))

theorem aliens_append (L L' : List (GTerm TSig)) :
    aliens M (L ++ L') = aliens M L ++ aliens M L' :=
  List.filter_append _ _

theorem aliens_perm {L L' : List (GTerm TSig)} (hp : L.Perm L') :
    (aliens M L).Perm (aliens M L') :=
  hp.filter _

namespace DenEq

theorem refl (L : List (GTerm TSig)) : DenEq M L L := ⟨.refl _, fun _ => rfl⟩

theorem symm {L L' : List (GTerm TSig)} (h : DenEq M L L') : DenEq M L' L :=
  ⟨h.1.symm, fun k => (h.2 k).symm⟩

theorem trans {L L' L'' : List (GTerm TSig)} (h₁ : DenEq M L L') (h₂ : DenEq M L' L'') :
    DenEq M L L'' :=
  ⟨h₁.1.trans h₂.1, fun k => (h₁.2 k).trans (h₂.2 k)⟩

include hM in
theorem of_perm {L L' : List (GTerm TSig)} (hp : L.Perm L') (hL : ∀ v ∈ L, Q v) : DenEq M L L' :=
  ⟨aliens_perm hp, fun k => encAt_perm hM k hp hL⟩

include hM in
theorem append {L L' N N' : List (GTerm TSig)} (hL : ∀ v ∈ L, Q v) (hL' : ∀ v ∈ L', Q v)
    (hN : ∀ v ∈ N, Q v) (hN' : ∀ v ∈ N', Q v) (h₁ : DenEq M L L') (h₂ : DenEq M N N') :
    DenEq M (L ++ N) (L' ++ N') := by
  refine ⟨?_, fun k => ?_⟩
  · rw [aliens_append, aliens_append]; exact h₁.1.append h₂.1
  · rw [encAt_append hM k hL hN, encAt_append hM k hL' hN', h₁.2 k, h₂.2 k]

end DenEq

include hM in
/-- A merge adds up to the two atoms it merges. -/
theorem denEq_combine {g f : GTerm TSig} (hgQ : Q g) (hfQ : Q f) (hm : Mergeable M g f) :
    DenEq M (M.combine g f).toList [g, f] := by
  have hkc := fun {h k} => hM.key_combine g f h k hgQ hfQ
  obtain ⟨k, hg, hf⟩ := hm
  refine ⟨?_, fun k' => ?_⟩
  · have : aliens M (M.combine g f).toList = [] := by
      cases hc : M.combine g f with
      | none => rfl
      | some h => simp [aliens, hkc hg hf hc]
    rw [this]
    simp [aliens, hg, hf]
  · simp only [encAt_cons, encAt_nil, oplus_none_right, valAt, hg, hf]
    by_cases hk : k = k'
    · subst hk
      simp only [ite_true]
      cases hc : M.combine g f with
      | none => simp [oplus, hc]
      | some h => simp [valAt, hkc hg hf hc, oplus, hc]
    · have hk' : ¬ (some k = some k') := fun h => hk (Option.some.inj h)
      simp only [hk', ite_false, oplus_none_left]
      cases hc : M.combine g f with
      | none => rfl
      | some h => simp [valAt, hkc hg hf hc, hk']

include hM in
/-- **Inserting an atom adds it.** -/
theorem denEq_ins {f : GTerm TSig} (hf : Q f) {R : List (GTerm TSig)} (hR : ∀ v ∈ R, Q v) :
    DenEq M (M.ins f R) (R ++ [f]) := by
  rcases ins_cases f R with ⟨l₁, g, l₂, rfl, -, hm, hi⟩ | ⟨-, hi⟩
  · rw [hi]
    have hl₁ : ∀ v ∈ l₁, Q v := fun v hv => hR v (by simp [hv])
    have hl₂ : ∀ v ∈ l₂, Q v := fun v hv => hR v (by simp [hv])
    have hg : Q g := hR g (by simp)
    have hc : ∀ v ∈ (M.combine g f).toList, Q v := fun v hv =>
      hM.closed g f v hg hf hm (Option.mem_toList.mp hv)
    have hgf : ∀ v ∈ [g, f], Q v := by simp [hg, hf]
    have hl₁gf := List.forall_mem_append.mpr ⟨hl₁, hgf⟩
    refine (DenEq.append hM (List.forall_mem_append.mpr ⟨hl₁, hc⟩) hl₁gf hl₂ hl₂
      (DenEq.append hM hl₁ hl₁ hc hgf (DenEq.refl l₁) (denEq_combine hM hg hf hm))
      (DenEq.refl l₂)).trans (DenEq.of_perm hM ?_ (List.forall_mem_append.mpr ⟨hl₁gf, hl₂⟩))
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact List.Perm.append_left l₁ (List.Perm.cons g (List.perm_append_singleton f l₂).symm)
  · rw [hi]; exact DenEq.refl _

include hM in
/-- **Inserting a list adds it.** -/
theorem denEq_foldr {R : List (GTerm TSig)} (hR : ∀ v ∈ R, Q v) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v) → DenEq M (L.foldr M.ins R) (R ++ L)
  | [], _ => by simpa using DenEq.refl R
  | b :: L, hL => by
      have hL' : ∀ v ∈ L, Q v := fun v hv => hL v (by simp [hv])
      have hb : Q b := hL b (by simp)
      rw [List.foldr_cons]
      refine (denEq_ins hM hb (forall_foldr_ins_Q hM hR hL')).trans ?_
      have hRL := List.forall_mem_append.mpr ⟨hR, hL'⟩
      refine (DenEq.append hM (forall_foldr_ins_Q hM hR hL') hRL (by simp [hb]) (by simp [hb])
        (denEq_foldr hR hL') (DenEq.refl [b])).trans
        (DenEq.of_perm hM ?_ (List.forall_mem_append.mpr ⟨hRL, by simp [hb]⟩))
      rw [List.append_assoc]
      exact List.Perm.append_left R (List.perm_append_comm (l₁ := L) (l₂ := [b]))

/-- Without an atom of the key `k`, there is no merge under it. -/
theorem encAt_of_forall {k : List (GTerm TSig)} :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, valAt M k v = none) → encAt M k L = none
  | [], _ => rfl
  | v :: vs, h => by
      rw [encAt_cons, h v (by simp), encAt_of_forall (fun w hw => h w (by simp [hw]))]
      rfl

/-- In a list without two atoms of one key, an atom with a key is there once exactly when it is
the list's merge under its key, and never more. -/
theorem count_keyed {k : List (GTerm TSig)} {v : GTerm TSig} (hv : M.key v = some k) :
    ∀ {L : List (GTerm TSig)}, NoMerge M L →
      L.count v = if encAt M k L = some v then 1 else 0
  | [], _ => by simp
  | w :: W, hn => by
      unfold NoMerge at hn
      rw [List.pairwise_cons] at hn
      obtain ⟨hw, hW⟩ := hn
      rw [List.count_cons, encAt_cons, count_keyed hv hW]
      by_cases hwk : M.key w = some k
      · have hnone : encAt M k W = none := by
          refine encAt_of_forall fun x hx => ?_
          unfold valAt
          split
          · next hxk => exact absurd ⟨k, hwk, hxk⟩ (hw x hx)
          · rfl
        have hval : valAt M k w = some w := by simp [valAt, hwk]
        rw [hnone, hval]
        by_cases hm : w = v
        · subst hm; simp [oplus]
        · have hm' : (w == v) = false := by simp [hm]
          simp [oplus, hm, hm']
      · have hval : valAt M k w = none := by simp [valAt, hwk]
        have hne : w ≠ v := by rintro rfl; exact hwk hv
        rw [hval, oplus_none_left]
        by_cases he : encAt M k W = some v <;> simp [he, hne]

/-- **A sorted list without two atoms of one key is determined by what it adds up to.** -/
theorem eq_of_denEq {L L' : List (GTerm TSig)} (hs : Sorted L) (hs' : Sorted L')
    (hn : NoMerge M L) (hn' : NoMerge M L') (h : DenEq M L L') : L = L' := by
  refine sorted_eq_of_perm hs hs' (List.perm_iff_count.mpr fun v => ?_)
  cases hv : M.key v with
  | none =>
      have hp : (fun v => (M.key v).isNone) v = true := by simp [hv]
      have := h.1.count_eq v
      simp only [aliens] at this
      rwa [List.count_filter (p := fun v => (M.key v).isNone) hp,
        List.count_filter (p := fun v => (M.key v).isNone) hp] at this
  | some k => rw [count_keyed hv hn, count_keyed hv hn', h.2 k]

end Den

end Tamalean.Metatheory.Theories.SymbolNormalizer
