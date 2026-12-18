module

public import Tamalean.Engine.Theory.DHGroupNormalize
public import Tamalean.Metatheory.Theories.ACU
public import Tamalean.Engine.Theory.Groups
import Tamalean.Metatheory.Theory.BagCountSound
import Tamalean.Metatheory.Theory.TermOrderSound

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# Signed bags: the group layer of the DH group, generic in `mult`, `inv`, `one`

Everything the group layer of `DHGroup.top` needs that does not mention `exp`,
`DH-neutral`, or the canonical-term predicate — so nothing here depends on the five
symbols being distinct.

* §1 — **atoms and `gflat`**: the signed atoms of a term are atoms and subterms
  (`gflat_atoms`); the group induction principle `gInduction`.
* §2 — **writing back**: `gflat` reads back what `genc` wrote (`gflat_genc`), which is the
  Lankford-normal-form analogue of ACU's `xflat_encode`; `xflat` sees `gList`
  (`xflat_genc`), which is how DH-group normal forms are AC-normal.
* §3 — **cancellation and the canonical pair**: the count laws of `cancelCommon`, and
  `nfPair` depends on its input only through the integer coefficients
  `gcoef x X = count x X.1 − count x X.2` (`nfPair_congr`).  A reduced pair (sorted,
  no atom on both sides) is its own canonical pair (`nfPair_of_reduced`).  A signed sum over a
  bag is kept by `nfPair` (`ssum_nfPair`).
* §4 — **coefficients of terms**: `coef x t := gcoef x (gflat t)` is additive under
  `gmul`, negated by `ginv`, zero at `one` (`coef_gmul`, `coef_ginv`, `coef_one`); hence
  `gmul` is associative and commutative on *all* terms (`gmul_assoc`, `gmul_comm`).
* §5 — **the equational steps**, in any theory `E` that contains AC for `mult`, the unit
  law, and four group laws (`HasGroup`): every term equals the normal form of its signed
  bag (`eq_gNF_gflat`).  That is `NormalizerCert.stays_equal` for the group layer.
-/

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)

variable {TSig : GTermSignature}

/-! ## §1  Atoms and `gflat` -/

section Flat

variable (mult inv one : TSig.FunSym)

/-- A **group atom**: neither a binary `mult`, nor a unary `inv`, nor `one`. -/
@[expose] def IsGAtom (t : GTerm TSig) : Prop :=
  ¬ Spine.IsApp mult t ∧ (∀ a, t ≠ .func inv [a]) ∧ t ≠ .func one []

/-- `v` occurs in the numerator or in the denominator. -/
@[expose] def InBag (v : GTerm TSig) (X : SBag TSig) : Prop := v ∈ X.1 ∨ v ∈ X.2

variable {mult inv one}

@[simp] theorem gadd_fst (X Y : SBag TSig) : (gadd X Y).1 = X.1 ++ Y.1 := rfl
@[simp] theorem gadd_snd (X Y : SBag TSig) : (gadd X Y).2 = X.2 ++ Y.2 := rfl

@[simp] theorem gadd_nil_left (X : SBag TSig) : gadd ([], []) X = X := rfl

@[simp] theorem gadd_nil_right (X : SBag TSig) : gadd X ([], []) = X := by
  simp [gadd]

theorem gflat_mult (a b : GTerm TSig) :
    gflat mult inv one (.func mult [a, b]) =
      gadd (gflat mult inv one a) (gflat mult inv one b) := by
  simp [gflat]

theorem gflat_inv (a : GTerm TSig) :
    gflat mult inv one (.func inv [a]) = (gflat mult inv one a).swap := by
  simp [gflat]

theorem gflat_one : gflat mult inv one (.func one [] : GTerm TSig) = ([], []) := by
  simp [gflat]

theorem isGAtom_func {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h₁ : ¬ (f = mult ∧ args.length = 2)) (h₂ : ¬ (f = inv ∧ args.length = 1))
    (h₃ : ¬ (f = one ∧ args = [])) : IsGAtom mult inv one (.func f args) := by
  refine ⟨Spine.not_expApp_func mult f args h₁, ?_, ?_⟩
  · intro a h
    simp only [GTerm.func.injEq] at h
    exact h₂ ⟨h.1, by rw [h.2]; rfl⟩
  · intro h
    simp only [GTerm.func.injEq] at h
    exact h₃ h

theorem isGAtom_fresh (n : Nat) : IsGAtom mult inv one (GTerm.fresh (TSig := TSig) (V := Empty) n) :=
  ⟨Spine.not_expApp_fresh n, fun _ => by simp, by simp⟩

theorem isGAtom_const (s : String) : IsGAtom mult inv one (GTerm.const (TSig := TSig) (V := Empty) s) :=
  ⟨Spine.not_expApp_const s, fun _ => by simp, by simp⟩

/-- A group atom is its own signed bag. -/
theorem gflat_atom {t : GTerm TSig} (h : IsGAtom mult inv one t) :
    gflat mult inv one t = ([t], []) := by
  match t with
  | .fresh _ => rfl
  | .const _ => rfl
  | .func f [] =>
      have hf : f ≠ one := fun hf => h.2.2 (by rw [hf])
      simp [gflat, hf]
  | .func f [a] =>
      have hf : f ≠ inv := fun hf => h.2.1 a (by rw [hf])
      simp [gflat, hf]
  | .func f [a, b] =>
      have hf : f ≠ mult := fun hf => h.1 ⟨a, b, by rw [hf]⟩
      simp [gflat, hf]
  | .func _ (_ :: _ :: _ :: _) => rfl

/-- **The group induction principle**: a term is a binary `mult`, a unary `inv`, `one`,
or a group atom. -/
theorem gInduction {motive : GTerm TSig → Prop}
    (mul : ∀ a b, motive a → motive b → motive (.func mult [a, b]))
    (neg : ∀ a, motive a → motive (.func inv [a]))
    (unit : motive (.func one []))
    (atom : ∀ t, IsGAtom mult inv one t → motive t) :
    ∀ t, motive t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => exact atom _ (isGAtom_fresh n)
  | const s => exact atom _ (isGAtom_const s)
  | func f args ih =>
      by_cases h₁ : f = mult ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := h₁
        match args, hl, ih with
        | [a, b], _, ih => exact mul a b (ih a (by simp)) (ih b (by simp))
      · by_cases h₂ : f = inv ∧ args.length = 1
        · obtain ⟨rfl, hl⟩ := h₂
          match args, hl, ih with
          | [a], _, ih => exact neg a (ih a (by simp))
        · by_cases h₃ : f = one ∧ args = []
          · obtain ⟨rfl, rfl⟩ := h₃
            exact unit
          · exact atom _ (isGAtom_func h₁ h₂ h₃)

/-- Every signed atom of a term is a group atom and a subterm. -/
theorem gflat_atoms : ∀ (t v : GTerm TSig), InBag v (gflat mult inv one t) →
    IsGAtom mult inv one v ∧ v.IsSubterm t := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      intro v hv
      rw [gflat_mult] at hv
      rcases hv with hv | hv <;> rcases List.mem_append.mp hv with h | h
      · exact ⟨(iha v (Or.inl h)).1, .func (by simp) (iha v (Or.inl h)).2⟩
      · exact ⟨(ihb v (Or.inl h)).1, .func (by simp) (ihb v (Or.inl h)).2⟩
      · exact ⟨(iha v (Or.inr h)).1, .func (by simp) (iha v (Or.inr h)).2⟩
      · exact ⟨(ihb v (Or.inr h)).1, .func (by simp) (ihb v (Or.inr h)).2⟩
  | neg a iha =>
      intro v hv
      rw [gflat_inv] at hv
      have hv' : InBag v (gflat mult inv one a) := hv.symm
      exact ⟨(iha v hv').1, .func (by simp) (iha v hv').2⟩
  | unit => intro v hv; rw [gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v hv
      rw [gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv]; exact ⟨ht, .refl _⟩
      · simp at hv

theorem isGAtom_of_inBag {t v : GTerm TSig} (h : InBag v (gflat mult inv one t)) :
    IsGAtom mult inv one v :=
  (gflat_atoms t v h).1

end Flat

/-! ## §2  Writing back: `genc` and `gflat` -/

section Encode

variable {mult inv one : TSig.FunSym}

@[simp] theorem gList_nil (P : List (GTerm TSig)) : gList mult inv one P [] = P := rfl

theorem gList_cons (P : List (GTerm TSig)) (q : GTerm TSig) (qs : List (GTerm TSig)) :
    gList mult inv one P (q :: qs) =
      sortedInsert (.func inv [encode mult one (q :: qs)]) P := rfl

theorem genc_def (P Q : List (GTerm TSig)) :
    genc mult inv one P Q = encode mult one (gList mult inv one P Q) := rfl

/-- The signed bag of a comb is the concatenation of its elements' signed bags. -/
theorem gflat_encode (L : List (GTerm TSig)) :
    gflat mult inv one (encode mult one L) =
      (L.flatMap (fun v => (gflat mult inv one v).1),
        L.flatMap (fun v => (gflat mult inv one v).2)) := by
  match L with
  | [] => exact gflat_one
  | c :: cs =>
      show gflat mult inv one (Spine.rebuild mult c cs) = _
      induction cs using Spine.snocRec with
      | nil => simp
      | snoc m a ih =>
          rw [Spine.rebuild_append_one, gflat_mult, ih]
          simp [gadd]

/-- On a list of group atoms, `flatMap` of the signed bags is the list itself, over
nothing. -/
theorem flatMap_atoms {L : List (GTerm TSig)} (h : ∀ v ∈ L, IsGAtom mult inv one v) :
    L.flatMap (fun v => (gflat mult inv one v).1) = L ∧
      L.flatMap (fun v => (gflat mult inv one v).2) = [] := by
  induction L with
  | nil => simp
  | cons c cs ih =>
      have ih' := ih (fun v hv => h v (by simp [hv]))
      rw [List.flatMap_cons, List.flatMap_cons, gflat_atom (h c (by simp)), ih'.1, ih'.2]
      simp

/-- Inserting into a list splits it. -/
theorem sortedInsert_split (x : GTerm TSig) :
    ∀ l : List (GTerm TSig), ∃ l₁ l₂, l = l₁ ++ l₂ ∧ sortedInsert x l = l₁ ++ x :: l₂
  | [] => ⟨[], [], rfl, rfl⟩
  | y :: ys => by
      rw [sortedInsert_cons]
      split
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · obtain ⟨l₁, l₂, h1, h2⟩ := sortedInsert_split x ys
        exact ⟨y :: l₁, l₂, by rw [h1]; rfl, by rw [h2]; rfl⟩

/-- Inserting an element below the last one inserts it before the last one. -/
theorem sortedInsert_append_of_le {x a : GTerm TSig} (h : TermOrder.le x a = true) :
    ∀ l : List (GTerm TSig), sortedInsert x (l ++ [a]) = sortedInsert x l ++ [a]
  | [] => by simp [sortedInsert, h]
  | y :: ys => by
      rw [List.cons_append, sortedInsert_cons, sortedInsert_cons]
      split
      · rfl
      · rw [sortedInsert_append_of_le h ys]; rfl

/-- Inserting an element above everything appends it. -/
theorem sortedInsert_of_forall_not_le {x : GTerm TSig} :
    ∀ {l : List (GTerm TSig)}, (∀ y ∈ l, TermOrder.le x y = false) →
      sortedInsert x l = l ++ [x]
  | [], _ => rfl
  | y :: ys, h => by
      rw [sortedInsert_cons, ite_eq_right (by simp [h y (by simp)]),
        sortedInsert_of_forall_not_le (fun z hz => h z (by simp [hz]))]
      rfl

theorem sortedInsert_ne_nil (x : GTerm TSig) (l : List (GTerm TSig)) : sortedInsert x l ≠ [] := by
  intro h
  have := sortedInsert_length x l
  rw [h] at this
  simp at this

/-- Appending to a nonempty comb is one more `mult` node. -/
theorem encode_append_one {L : List (GTerm TSig)} (hL : L ≠ []) (a : GTerm TSig) :
    encode mult one (L ++ [a]) = .func mult [encode mult one L, a] := by
  match L, hL with
  | c :: cs, _ => exact Spine.rebuild_append_one mult c a cs

/-- The comb of a list of group atoms is a pure numerator. -/
theorem gflat_encode_atoms {L : List (GTerm TSig)} (h : ∀ v ∈ L, IsGAtom mult inv one v) :
    gflat mult inv one (encode mult one L) = (L, []) := by
  rw [gflat_encode, (flatMap_atoms h).1, (flatMap_atoms h).2]

/-- **`gflat` reads back what `genc` wrote**, on lists of group atoms. -/
theorem gflat_genc {P Q : List (GTerm TSig)} (hP : ∀ v ∈ P, IsGAtom mult inv one v)
    (hQ : ∀ v ∈ Q, IsGAtom mult inv one v) :
    gflat mult inv one (genc mult inv one P Q) = (P, Q) := by
  match Q, hQ with
  | [], _ => exact gflat_encode_atoms hP
  | q :: qs, hQ =>
      rw [genc_def, gList_cons]
      obtain ⟨P₁, P₂, hP12, hins⟩ :=
        sortedInsert_split (.func inv [encode mult one (q :: qs)]) P
      have hi : gflat mult inv one (.func inv [encode mult one (q :: qs)]) = ([], q :: qs) := by
        rw [gflat_inv, gflat_encode_atoms hQ]; rfl
      have h₁ := flatMap_atoms (mult := mult) (inv := inv) (one := one)
        (L := P₁) (fun v hv => hP v (by rw [hP12]; simp [hv]))
      have h₂ := flatMap_atoms (mult := mult) (inv := inv) (one := one)
        (L := P₂) (fun v hv => hP v (by rw [hP12]; simp [hv]))
      rw [hins, gflat_encode]
      simp only [List.flatMap_append, List.flatMap_cons, hi, h₁.1, h₁.2, h₂.1, h₂.2]
      simp [hP12]

/-- The `mult`-atoms of a Lankford normal form are `ACU` atoms. -/
theorem gList_acuAtoms {P Q : List (GTerm TSig)} (hP : ∀ v ∈ P, IsGAtom mult inv one v) :
    ∀ v ∈ gList mult inv one P Q, ACU.IsAtom mult one v := by
  intro v hv
  match Q, hv with
  | [], hv => exact ⟨(hP v hv).1, (hP v hv).2.2⟩
  | q :: qs, hv =>
      rcases sortedInsert_mem hv with h | h
      · subst h
        exact ⟨Spine.not_expApp_of_len (by simp), by simp⟩
      · exact ⟨(hP v h).1, (hP v h).2.2⟩

/-- `xflat` sees the `mult`-atoms `gList` wrote. -/
theorem xflat_genc {P Q : List (GTerm TSig)} (hP : ∀ v ∈ P, IsGAtom mult inv one v) :
    xflat mult one (genc mult inv one P Q) = gList mult inv one P Q :=
  ACU.xflat_encode (gList_acuAtoms hP)

theorem gList_sorted {P : List (GTerm TSig)} (hP : Sorted P) (Q : List (GTerm TSig)) :
    Sorted (gList mult inv one P Q) := by
  match Q with
  | [] => exact hP
  | q :: qs => exact sortedInsert_sorted TermOrder.le_total TermOrder.le_trans' _ hP

/-- A Lankford normal form that is a fresh name has that name as a numerator atom. -/
theorem genc_eq_fresh {P Q : List (GTerm TSig)} {n : Nat}
    (h : genc mult inv one P Q = .fresh n) : GTerm.fresh n ∈ P := by
  have hl := ACU.encode_eq_fresh h
  match Q, hl with
  | [], hl => rw [gList_nil] at hl; rw [hl]; simp
  | q :: qs, hl =>
      have hmem : GTerm.fresh n ∈ sortedInsert (.func inv [encode mult one (q :: qs)]) P := by
        rw [← gList_cons, hl]; simp
      rcases sortedInsert_mem hmem with h' | h'
      · cases h'
      · exact h'

end Encode

/-! ## §3  Cancellation and the canonical pair -/

section Cancel

/-- **The cancellation law**: `cancelCommon` keeps each atom with the truncated
difference of its multiplicities. -/
theorem count_cancelCommon (x : GTerm TSig) : ∀ P Q : List (GTerm TSig),
    List.count x (cancelCommon P Q).1 = List.count x P - List.count x Q ∧
      List.count x (cancelCommon P Q).2 = List.count x Q - List.count x P
  | [], Q => by simp [cancelCommon]
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · have ih := count_cancelCommon x ps (Q.erase p)
        simp only [cancelCommon, ite_eq_left hp]
        rw [ih.1, ih.2, List.count_erase, List.count_cons]
        by_cases hpx : p = x
        · subst hpx
          have : 0 < List.count p Q := List.count_pos_iff.mpr hp
          simp only [beq_self_eq_true, ite_true]
          omega
        · have hb : (p == x) = false := beq_false_of_ne hpx
          simp only [hb, Bool.false_eq_true, ite_false]
          omega
      · have ih := count_cancelCommon x ps Q
        simp only [cancelCommon, ite_eq_right hp]
        rw [List.count_cons, List.count_cons, ih.1, ih.2]
        by_cases hpx : p = x
        · subst hpx
          have : List.count p Q = 0 := List.count_eq_zero.mpr hp
          simp only [beq_self_eq_true, ite_true]
          omega
        · have hb : (p == x) = false := beq_false_of_ne hpx
          simp only [hb, Bool.false_eq_true, ite_false]
          omega

theorem mem_cancelCommon {v : GTerm TSig} {P Q : List (GTerm TSig)}
    (h : InBag v (cancelCommon P Q)) : InBag v (P, Q) := by
  obtain ⟨h1, h2⟩ := count_cancelCommon v P Q
  rcases h with h | h
  · have := List.count_pos_iff.mpr h
    exact Or.inl (List.count_pos_iff.mp (show 0 < List.count v P by omega))
  · have := List.count_pos_iff.mpr h
    exact Or.inr (List.count_pos_iff.mp (show 0 < List.count v Q by omega))

/-- The integer coefficient of atom `x` in a signed bag. -/
@[expose] def gcoef (x : GTerm TSig) (X : SBag TSig) : Int :=
  (List.count x X.1 : Int) - (List.count x X.2 : Int)

@[simp] theorem gcoef_gadd (x : GTerm TSig) (X Y : SBag TSig) :
    gcoef x (gadd X Y) = gcoef x X + gcoef x Y := by
  simp only [gcoef, gadd_fst, gadd_snd, List.count_append]
  omega

@[simp] theorem gcoef_swap (x : GTerm TSig) (X : SBag TSig) :
    gcoef x X.swap = - gcoef x X := by
  simp only [gcoef, Prod.fst_swap, Prod.snd_swap]
  omega

@[simp] theorem gcoef_nil (x : GTerm TSig) : gcoef x (([], []) : SBag TSig) = 0 := by
  simp [gcoef]

theorem count_nfPair (x : GTerm TSig) (X : SBag TSig) :
    List.count x (nfPair X).1 = List.count x X.1 - List.count x X.2 ∧
      List.count x (nfPair X).2 = List.count x X.2 - List.count x X.1 := by
  simp only [nfPair, (perm_insertAll_nil _).count_eq]
  exact count_cancelCommon x X.1 X.2

theorem gcoef_nfPair (x : GTerm TSig) (X : SBag TSig) : gcoef x (nfPair X) = gcoef x X := by
  obtain ⟨h1, h2⟩ := count_nfPair x X
  simp only [gcoef, h1, h2]
  omega

theorem mem_nfPair {v : GTerm TSig} {X : SBag TSig} (h : InBag v (nfPair X)) : InBag v X := by
  obtain ⟨h1, h2⟩ := count_nfPair v X
  rcases h with h | h
  · have := List.count_pos_iff.mpr h
    exact Or.inl (List.count_pos_iff.mp (by omega))
  · have := List.count_pos_iff.mpr h
    exact Or.inr (List.count_pos_iff.mp (by omega))

/-- A signed bag in canonical shape: both lists sorted, and no atom on both sides. -/
structure Reduced (X : SBag TSig) : Prop where
  sorted₁ : Sorted X.1
  sorted₂ : Sorted X.2
  disjoint : ∀ x, List.count x X.1 = 0 ∨ List.count x X.2 = 0

theorem reduced_nfPair (X : SBag TSig) : Reduced (nfPair X) where
  sorted₁ := insertAll_sorted _ sorted_nil
  sorted₂ := insertAll_sorted _ sorted_nil
  disjoint x := by
    obtain ⟨h1, h2⟩ := count_nfPair x X
    omega

/-- On a reduced bag, the counts are the positive and negative parts of the
coefficient. -/
theorem Reduced.count_eq {X : SBag TSig} (hX : Reduced X) (x : GTerm TSig) :
    (List.count x X.1 : Int) = max (gcoef x X) 0 ∧
      (List.count x X.2 : Int) = max (- gcoef x X) 0 := by
  have := hX.disjoint x
  simp only [gcoef]
  omega

/-- **Reduced bags are determined by their coefficients.** -/
theorem Reduced.ext {X Y : SBag TSig} (hX : Reduced X) (hY : Reduced Y)
    (h : ∀ x, gcoef x X = gcoef x Y) : X = Y := by
  have hc : ∀ x, List.count x X.1 = List.count x Y.1 ∧ List.count x X.2 = List.count x Y.2 := by
    intro x
    have hx := hX.count_eq x
    have hy := hY.count_eq x
    rw [h x] at hx
    omega
  refine Prod.ext ?_ ?_
  · exact sorted_eq_of_perm hX.sorted₁ hY.sorted₁ (List.perm_iff_count.mpr fun x => (hc x).1)
  · exact sorted_eq_of_perm hX.sorted₂ hY.sorted₂ (List.perm_iff_count.mpr fun x => (hc x).2)

/-- **`nfPair` is a function of the coefficients.** -/
theorem nfPair_congr {X Y : SBag TSig} (h : ∀ x, gcoef x X = gcoef x Y) :
    nfPair X = nfPair Y :=
  (reduced_nfPair X).ext (reduced_nfPair Y) (fun x => by rw [gcoef_nfPair, gcoef_nfPair, h])

/-- A reduced bag is its own canonical pair. -/
theorem nfPair_of_reduced {X : SBag TSig} (hX : Reduced X) : nfPair X = X :=
  (reduced_nfPair X).ext hX (fun x => gcoef_nfPair x X)

theorem reduced_of_sorted_nil {P : List (GTerm TSig)} (hP : Sorted P) : Reduced (P, []) where
  sorted₁ := hP
  sorted₂ := sorted_nil
  disjoint _ := Or.inr rfl

end Cancel

/-! ## Signed sums read only the coefficients -/

section SignedSum

theorem perm_sum_int {l₁ l₂ : List Int} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- The signed sum of `F` over a signed bag: over the numerator, minus over the denominator. -/
@[expose] def ssum (F : GTerm TSig → Int) (X : SBag TSig) : Int := (X.1.map F).sum - (X.2.map F).sum

theorem ssum_gadd (F : GTerm TSig → Int) (X Y : SBag TSig) :
    ssum F (gadd X Y) = ssum F X + ssum F Y := by
  simp only [ssum, gadd_fst, gadd_snd, List.map_append, List.sum_append]
  omega

theorem ssum_swap (F : GTerm TSig → Int) (X : SBag TSig) : ssum F X.swap = - ssum F X := by
  simp only [ssum, Prod.fst_swap, Prod.snd_swap]
  omega

theorem ssum_zero (X : SBag TSig) : ssum (fun _ => (0 : Int)) X = 0 := by
  simp [ssum]

theorem ssum_cancelCommon (F : GTerm TSig → Int) :
    ∀ P Q : List (GTerm TSig), ssum F (cancelCommon P Q) = ssum F (P, Q)
  | [], qs => by simp [cancelCommon, ssum]
  | p :: ps, qs => by
      by_cases hp : p ∈ qs
      · have ih := ssum_cancelCommon F ps (qs.erase p)
        have hs : (qs.map F).sum = F p + ((qs.erase p).map F).sum := by
          rw [perm_sum_int ((List.perm_cons_erase hp).map F)]
          simp
        simp only [cancelCommon, hp, ↓reduceIte]
        rw [ih]
        simp only [ssum, List.map_cons, List.sum_cons] at hs ⊢
        omega
      · have ih := ssum_cancelCommon F ps qs
        simp only [cancelCommon, hp, ↓reduceIte]
        simp only [ssum, List.map_cons, List.sum_cons] at ih ⊢
        omega

/-- **Cancelling and sorting keep a signed sum.** -/
theorem ssum_nfPair (F : GTerm TSig → Int) (X : SBag TSig) : ssum F (nfPair X) = ssum F X := by
  have h1 := perm_sum_int ((perm_insertAll_nil (cancelCommon X.1 X.2).1).map F)
  have h2 := perm_sum_int ((perm_insertAll_nil (cancelCommon X.1 X.2).2).map F)
  have h := ssum_cancelCommon F X.1 X.2
  simp only [ssum, nfPair] at h ⊢
  rw [h1, h2, h]

end SignedSum

/-! ## §4  Coefficients of terms -/

section Coef

variable {mult inv one : TSig.FunSym}

variable (mult inv one) in
/-- The integer coefficient of atom `x` in the group expression `t`. -/
@[expose] def coef (x t : GTerm TSig) : Int := gcoef x (gflat mult inv one t)

theorem gNF_def (X : SBag TSig) :
    gNF mult inv one X = genc mult inv one (nfPair X).1 (nfPair X).2 := rfl

theorem gNF_congr {X Y : SBag TSig} (h : ∀ x, gcoef x X = gcoef x Y) :
    gNF mult inv one X = gNF mult inv one Y := by
  rw [gNF_def, gNF_def, nfPair_congr h]

theorem gNF_of_reduced {X : SBag TSig} (hX : Reduced X) :
    gNF mult inv one X = genc mult inv one X.1 X.2 := by
  rw [gNF_def, nfPair_of_reduced hX]

/-- `gflat` reads back the canonical pair `gNF` encoded, when the bag holds group
atoms. -/
theorem gflat_gNF {X : SBag TSig} (hX : ∀ v, InBag v X → IsGAtom mult inv one v) :
    gflat mult inv one (gNF mult inv one X) = nfPair X := by
  rw [gNF_def]
  exact gflat_genc (fun v hv => hX v (mem_nfPair (Or.inl hv)))
    (fun v hv => hX v (mem_nfPair (Or.inr hv)))

theorem coef_gNF {X : SBag TSig} (hX : ∀ v, InBag v X → IsGAtom mult inv one v)
    (x : GTerm TSig) : coef mult inv one x (gNF mult inv one X) = gcoef x X := by
  rw [coef, gflat_gNF hX, gcoef_nfPair]

theorem inBag_gadd {v : GTerm TSig} {X Y : SBag TSig} (h : InBag v (gadd X Y)) :
    InBag v X ∨ InBag v Y := by
  rcases h with h | h <;> rcases List.mem_append.mp h with h' | h'
  · exact Or.inl (Or.inl h')
  · exact Or.inr (Or.inl h')
  · exact Or.inl (Or.inr h')
  · exact Or.inr (Or.inr h')

theorem atoms_gadd_gflat (a b : GTerm TSig) :
    ∀ v, InBag v (gadd (gflat mult inv one a) (gflat mult inv one b)) →
      IsGAtom mult inv one v := by
  intro v hv
  rcases inBag_gadd hv with h | h
  · exact isGAtom_of_inBag h
  · exact isGAtom_of_inBag h

theorem atoms_swap_gflat (a : GTerm TSig) :
    ∀ v, InBag v (gflat mult inv one a).swap → IsGAtom mult inv one v :=
  fun _ hv => isGAtom_of_inBag (Or.symm hv)

@[simp] theorem coef_gmul (x a b : GTerm TSig) :
    coef mult inv one x (gmul mult inv one a b) =
      coef mult inv one x a + coef mult inv one x b := by
  rw [gmul, coef_gNF (atoms_gadd_gflat a b), gcoef_gadd]; rfl

@[simp] theorem coef_ginv (x a : GTerm TSig) :
    coef mult inv one x (ginv mult inv one a) = - coef mult inv one x a := by
  rw [ginv, coef_gNF (atoms_swap_gflat a), gcoef_swap]; rfl

@[simp] theorem coef_one (x : GTerm TSig) : coef mult inv one x (.func one []) = 0 := by
  rw [coef, gflat_one, gcoef_nil]

theorem gmul_comm (a b : GTerm TSig) : gmul mult inv one a b = gmul mult inv one b a := by
  unfold gmul
  exact gNF_congr (fun x => by simp only [gcoef_gadd]; omega)

theorem gmul_assoc (a b c : GTerm TSig) :
    gmul mult inv one (gmul mult inv one a b) c = gmul mult inv one a (gmul mult inv one b c) := by
  unfold gmul
  refine gNF_congr (fun x => ?_)
  have h1 := coef_gmul (mult := mult) (inv := inv) (one := one) x a b
  have h2 := coef_gmul (mult := mult) (inv := inv) (one := one) x b c
  simp only [gmul, coef] at h1 h2
  simp only [gcoef_gadd, h1, h2]
  omega

/-- `one` is a left unit of the product up to normalization of the other factor. -/
theorem gmul_one_left (a : GTerm TSig) :
    gmul mult inv one (.func one []) a = gNF mult inv one (gflat mult inv one a) := by
  rw [gmul, gflat_one, gadd_nil_left]

theorem gmul_one_right (a : GTerm TSig) :
    gmul mult inv one a (.func one []) = gNF mult inv one (gflat mult inv one a) := by
  rw [gmul, gflat_one, gadd_nil_right]

/-- A product that is a fresh name exposes a fresh numerator atom of a factor. -/
theorem gNF_eq_fresh {X : SBag TSig} {n : Nat} (h : gNF mult inv one X = .fresh n) :
    GTerm.fresh n ∈ X.1 := by
  rw [gNF_def] at h
  have h1 := genc_eq_fresh h
  obtain ⟨c1, _⟩ := count_nfPair (GTerm.fresh n) X
  have := List.count_pos_iff.mpr h1
  exact List.count_pos_iff.mp (by omega)

/-! ### Degrees

The degree of a group expression (`SymbolGroup.degree`), of the atoms of a kind `q`, is the number
of such atoms in the numerator of its signed bag less that in the denominator (`degree_eq_gdeg`).
Cancellation removes one atom from each, so the degree of a product is the sum of the factors'
(`degree_gmul`): the degree law of the group of exponents. -/

/-- The degree of a signed bag, of the atoms of the kind `q`. -/
def gdeg (q : GTerm TSig → Bool) (X : SBag TSig) : Int := (X.1.countP q : Int) - X.2.countP q

theorem gdeg_cancelCommon (q : GTerm TSig → Bool) : ∀ P Q : List (GTerm TSig),
    gdeg q (cancelCommon P Q) = (P.countP q : Int) - Q.countP q
  | [], Q => by simp [cancelCommon, gdeg]
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · have ih := gdeg_cancelCommon q ps (Q.erase p)
        have hc := (List.perm_cons_erase hp).countP_eq q
        simp only [cancelCommon, ite_eq_left hp, List.countP_cons] at ih hc ⊢
        rw [ih, hc]
        split <;> omega
      · have ih := gdeg_cancelCommon q ps Q
        simp only [cancelCommon, ite_eq_right hp, gdeg, List.countP_cons] at ih ⊢
        split <;> omega

theorem gdeg_nfPair (q : GTerm TSig → Bool) (X : SBag TSig) : gdeg q (nfPair X) = gdeg q X := by
  have h := gdeg_cancelCommon q X.1 X.2
  simp only [gdeg, nfPair, (perm_insertAll_nil _).countP_eq] at h ⊢
  exact h

/-- The degree of a group expression is that of its signed bag. -/
theorem degree_eq_gdeg (q : GTerm TSig → Bool) (t : GTerm TSig) :
    (SymbolGroup.mk mult (some inv) one).degree q t = gdeg q (gflat mult inv one t) := by
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      rw [gflat_mult, SymbolGroup.degree, ite_eq_left rfl, iha, ihb]
      simp only [gdeg, gadd_fst, gadd_snd, List.countP_append]
      omega
  | neg a iha =>
      rw [gflat_inv, SymbolGroup.degree, ite_eq_left rfl, iha]
      simp only [gdeg, Prod.fst_swap, Prod.snd_swap]
      omega
  | unit => rw [gflat_one, SymbolGroup.degree, ite_eq_left rfl]; rfl
  | atom t ht =>
      rw [gflat_atom ht]
      have hg : gdeg q ([t], []) = bif q t then 1 else 0 := by
        cases hq : q t <;> simp [gdeg, hq]
      rw [hg]
      match t, ht with
      | .fresh _, _ => rfl
      | .const _, _ => rfl
      | .func f [], ht =>
          have hf : f ≠ one := fun hf => ht.2.2 (by rw [hf])
          simp [SymbolGroup.degree, hf]
      | .func f [a], ht =>
          have hf : f ≠ inv := fun hf => ht.2.1 a (by rw [hf])
          simp [SymbolGroup.degree, Ne.symm hf]
      | .func f [a, b], ht =>
          have hf : f ≠ mult := fun hf => ht.1 ⟨a, b, by rw [hf]⟩
          simp [SymbolGroup.degree, hf]
      | .func _ (_ :: _ :: _ :: _), _ => rfl

theorem degree_gNF (q : GTerm TSig → Bool) {X : SBag TSig}
    (hX : ∀ v, InBag v X → IsGAtom mult inv one v) :
    (SymbolGroup.mk mult (some inv) one).degree q (gNF mult inv one X) = gdeg q X := by
  rw [degree_eq_gdeg, gflat_gNF hX, gdeg_nfPair]

/-- **The coefficient of a term in a group expression is its count in the signed bag.** -/
theorem coeff_eq_gcoef (u t : GTerm TSig) :
    (SymbolGroup.mk mult (some inv) one).coeff u t = gcoef u (gflat mult inv one t) := by
  rw [SymbolGroup.coeff, degree_eq_gdeg]
  simp only [gdeg, gcoef, List.count]
  congr 2

/-- **The degree of a product** is the sum of its factors' degrees. -/
theorem degree_gmul (q : GTerm TSig → Bool) (a b : GTerm TSig) :
    (SymbolGroup.mk mult (some inv) one).degree q (gmul mult inv one a b) =
      (SymbolGroup.mk mult (some inv) one).degree q a +
        (SymbolGroup.mk mult (some inv) one).degree q b := by
  rw [gmul, degree_gNF q (atoms_gadd_gflat a b), degree_eq_gdeg, degree_eq_gdeg]
  simp only [gdeg, gadd_fst, gadd_snd, List.countP_append]
  omega

/-- …and that of an inverse its negation. -/
theorem degree_ginv (q : GTerm TSig → Bool) (a : GTerm TSig) :
    (SymbolGroup.mk mult (some inv) one).degree q (ginv mult inv one a) =
      - (SymbolGroup.mk mult (some inv) one).degree q a := by
  rw [ginv, degree_gNF q (atoms_swap_gflat a), degree_eq_gdeg]
  simp only [gdeg, Prod.fst_swap, Prod.snd_swap]
  omega

/-- **The degree law of the group of exponents**, for a normalizer that normalizes a product and
an inverse as the group's normal form of its normalized arguments (`gmul`, `ginv`) and fixes the
unit: the degrees add up exactly (`degree_gmul`, `degree_ginv`).  Every carrier of the DH group
is one (`DHCarrier.degreeLaw`), the DH group's own normalizer first (`expGroup_degreeLaw`). -/
theorem degreeLaw_of_ops {nrm : GTerm TSig → GTerm TSig}
    (hmul : ∀ a b, nrm (.func mult [a, b]) = gmul mult inv one (nrm a) (nrm b))
    (hinv : ∀ a, nrm (.func inv [a]) = ginv mult inv one (nrm a))
    (hone : nrm (.func one []) = .func one []) :
    (SymbolGroup.mk mult (some inv) one).DegreeLaw nrm where
  mul q a b := by
    show (SymbolGroup.mk mult (some inv) one).degree q (nrm (.func mult [a, b])) % _ = _
    rw [hmul, degree_gmul]
  inv q a := by
    show (SymbolGroup.mk mult (some inv) one).degree q (nrm (.func inv [a])) % _ = _
    rw [hinv, degree_ginv]
  unit q := by
    show (SymbolGroup.mk mult (some inv) one).degree q (nrm (.func one [])) % _ = _
    rw [hone]
    simp [SymbolGroup.degree]

end Coef

/-! ## §5  The equational steps, in any theory containing the group laws -/

section Steps

/-- `E` contains AC for `mult` with unit `one`, and the four group laws the group layer
uses: `x·x⁻¹ = 1`, `(x⁻¹)⁻¹ = x`, `x⁻¹·y⁻¹ = (x·y)⁻¹`, `1⁻¹ = 1`.  Everything §5 proves
holds in every such theory. -/
structure HasGroup (E : Equations TSig) (mult inv one : TSig.FunSym) : Prop where
  acu : ACU.HasACU E mult one
  inv_right : ∀ x, EquationalEq E (.func mult [x, .func inv [x]]) (.func one [])
  inv_inv : ∀ x, EquationalEq E (.func inv [.func inv [x]]) x
  inv_mult : ∀ x y, EquationalEq E (.func mult [.func inv [x], .func inv [y]])
    (.func inv [.func mult [x, y]])
  inv_one : EquationalEq E (.func inv [.func one []]) (.func one [])

variable {E : Equations TSig} {mult inv one : TSig.FunSym}

/-- Congruence at a unary head. -/
theorem congr1 (f : TSig.FunSym) {a a' : GTerm TSig} (ha : EquationalEq E a a') :
    EquationalEq E (.func f [a]) (.func f [a']) :=
  .congr (.cons ha .nil)

/-- **The group laws from the axioms**: AC with a unit and `x·x⁻¹ = 1`. -/
theorem HasGroup.ofAxioms (hA : ACU.HasACU E mult one)
    (hinv : ∀ x, EquationalEq E (.func mult [x, .func inv [x]]) (.func one [])) :
    HasGroup E mult inv one where
  acu := hA
  inv_right := hinv
  inv_inv x := by
    -- `x⁻¹⁻¹ = x⁻¹⁻¹·(x·x⁻¹) = x·(x⁻¹·x⁻¹⁻¹) = x`
    refine (ACU.eq_unit hA _).symm.trans ?_
    refine (ACU.congr2 mult (.refl _) (hinv x).symm).trans ?_
    refine (ACU.eq_comm hA _ _).trans ?_
    refine (ACU.eq_assoc hA _ _ _).symm.trans ?_
    refine (ACU.congr2 mult (.refl _) (hinv _)).trans ?_
    exact ACU.eq_unit hA x
  inv_mult x y := by
    -- `x⁻¹·y⁻¹ = ((x⁻¹·y⁻¹)·(x·y))·(x·y)⁻¹ = ((x·x⁻¹)·(y·y⁻¹))·(x·y)⁻¹ = (x·y)⁻¹`
    refine (ACU.eq_unit hA _).symm.trans ?_
    refine (ACU.congr2 mult (.refl _) (hinv (.func mult [x, y])).symm).trans ?_
    refine (ACU.eq_assoc hA _ _ _).trans ?_
    refine (ACU.congr2 mult ((ACU.eq_middle_four hA _ _ _ _).trans
      (ACU.congr2 mult ((ACU.eq_comm hA _ _).trans (hinv x))
        ((ACU.eq_comm hA _ _).trans (hinv y)))) (.refl _)).trans ?_
    refine (ACU.congr2 mult (ACU.eq_unit hA _) (.refl _)).trans ?_
    exact ACU.eq_unit_left hA _
  inv_one := (ACU.eq_unit_left hA _).symm.trans (hinv _)

variable (mult inv one) in
/-- The unnormalized **signed encoding** of a bag: `mult(comb P, inv(comb Q))`. -/
@[expose] def senc (X : SBag TSig) : GTerm TSig :=
  .func mult [encode mult one X.1, .func inv [encode mult one X.2]]

section
variable (h : HasGroup E mult inv one)
include h

/-- Products of signed encodings add their bags. -/
theorem eq_senc_gadd (X Y : SBag TSig) :
    EquationalEq E (.func mult [senc mult inv one X, senc mult inv one Y])
      (senc mult inv one (gadd X Y)) := by
  refine (ACU.eq_middle_four h.acu _ _ _ _).trans ?_
  refine ACU.congr2 mult (ACU.eq_encode_append h.acu X.1 Y.1) ?_
  refine (h.inv_mult _ _).trans ?_
  exact congr1 inv (ACU.eq_encode_append h.acu X.2 Y.2)

/-- Inverting a signed encoding swaps its bag. -/
theorem eq_senc_swap (X : SBag TSig) :
    EquationalEq E (.func inv [senc mult inv one X]) (senc mult inv one X.swap) := by
  refine (h.inv_mult _ _).symm.trans ?_
  refine (ACU.congr2 mult (.refl _) (h.inv_inv _)).trans ?_
  exact ACU.eq_comm h.acu _ _

/-- `x = x · one⁻¹`. -/
private theorem eq_unit_inv (x : GTerm TSig) :
    EquationalEq E x (.func mult [x, .func inv [.func one []]]) :=
  ((ACU.congr2 mult (.refl _) h.inv_one).trans (ACU.eq_unit h.acu _)).symm

/-- **Every term equals the signed encoding of its signed bag.** -/
theorem eq_senc_gflat :
    ∀ t : GTerm TSig, EquationalEq E t (senc mult inv one (gflat mult inv one t)) := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      rw [gflat_mult]
      exact (ACU.congr2 mult iha ihb).trans (eq_senc_gadd h _ _)
  | neg a iha =>
      rw [gflat_inv]
      exact (congr1 inv iha).trans (eq_senc_swap h _)
  | unit =>
      rw [gflat_one]
      exact eq_unit_inv h _
  | atom t ht =>
      rw [gflat_atom ht]
      exact eq_unit_inv h t

theorem eq_senc_perm {X Y : SBag TSig} (h1 : X.1.Perm Y.1) (h2 : X.2.Perm Y.2) :
    EquationalEq E (senc mult inv one X) (senc mult inv one Y) :=
  ACU.congr2 mult (ACU.eq_encode_perm h.acu h1) (congr1 inv (ACU.eq_encode_perm h.acu h2))

/-- **Cancelling common atoms is derivable.** -/
theorem eq_senc_cancel : ∀ P Q : List (GTerm TSig),
    EquationalEq E (senc mult inv one (P, Q)) (senc mult inv one (cancelCommon P Q))
  | [], Q => by simp only [cancelCommon]; exact .refl _
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · simp only [cancelCommon, ite_eq_left hp]
        refine .trans ?_ (eq_senc_cancel ps (Q.erase p))
        have hQ : EquationalEq E (encode mult one Q)
            (.func mult [p, encode mult one (Q.erase p)]) :=
          (ACU.eq_encode_perm h.acu (List.perm_cons_erase hp)).trans
            (ACU.eq_encode_cons h.acu _ _)
        show EquationalEq E (.func mult [encode mult one (p :: ps), .func inv [encode mult one Q]])
          (.func mult [encode mult one ps, .func inv [encode mult one (Q.erase p)]])
        refine (ACU.congr2 mult (ACU.eq_encode_cons h.acu p ps) (congr1 inv hQ)).trans ?_
        refine (ACU.congr2 mult (.refl _) (h.inv_mult _ _).symm).trans ?_
        refine (ACU.eq_middle_four h.acu _ _ _ _).trans ?_
        refine (ACU.congr2 mult (h.inv_right p) (.refl _)).trans ?_
        exact ACU.eq_unit_left h.acu _
      · simp only [cancelCommon, ite_eq_right hp]
        have ih := eq_senc_cancel ps Q
        show EquationalEq E (.func mult [encode mult one (p :: ps), .func inv [encode mult one Q]])
          (.func mult [encode mult one (p :: (cancelCommon ps Q).1),
            .func inv [encode mult one (cancelCommon ps Q).2]])
        refine (ACU.congr2 mult (ACU.eq_encode_cons h.acu p ps) (.refl _)).trans ?_
        refine (ACU.eq_assoc h.acu _ _ _).symm.trans ?_
        refine (ACU.congr2 mult (.refl p) ih).trans ?_
        refine (ACU.eq_assoc h.acu _ _ _).trans ?_
        exact ACU.congr2 mult (ACU.eq_encode_cons h.acu p _).symm (.refl _)

/-- A signed encoding equals the Lankford normal form of the same bag. -/
theorem eq_senc_genc (P Q : List (GTerm TSig)) :
    EquationalEq E (senc mult inv one (P, Q)) (genc mult inv one P Q) := by
  match Q with
  | [] =>
      show EquationalEq E (.func mult [encode mult one P, .func inv [.func one []]])
        (encode mult one P)
      exact (eq_unit_inv h _).symm
  | q :: qs =>
      rw [genc_def, gList_cons]
      refine .symm ?_
      refine (ACU.eq_encode_perm h.acu (perm_sortedInsert _ P)).trans ?_
      refine (ACU.eq_encode_cons h.acu _ _).trans ?_
      exact ACU.eq_comm h.acu _ _

/-- A signed encoding equals the group normal form of its bag. -/
theorem eq_senc_gNF (X : SBag TSig) :
    EquationalEq E (senc mult inv one X) (gNF mult inv one X) := by
  refine (eq_senc_cancel h X.1 X.2).trans ?_
  refine (eq_senc_perm h (X := cancelCommon X.1 X.2) (Y := nfPair X)
    (perm_insertAll_nil _).symm (perm_insertAll_nil _).symm).trans ?_
  exact eq_senc_genc h _ _

/-- **Every term equals the group normal form of its signed bag.** -/
theorem eq_gNF_gflat (t : GTerm TSig) :
    EquationalEq E t (gNF mult inv one (gflat mult inv one t)) :=
  (eq_senc_gflat h t).trans (eq_senc_gNF h _)

/-- A `mult` node equals the product `gmul` computes. -/
theorem eq_gmul (a b : GTerm TSig) :
    EquationalEq E (.func mult [a, b]) (gmul mult inv one a b) := by
  have := eq_gNF_gflat h (.func mult [a, b])
  rwa [gflat_mult] at this

/-- An `inv` node equals the inverse `ginv` computes. -/
theorem eq_ginv (a : GTerm TSig) :
    EquationalEq E (.func inv [a]) (ginv mult inv one a) := by
  have := eq_gNF_gflat h (.func inv [a])
  rwa [gflat_inv] at this

end

end Steps

end Tamalean.Metatheory.Theories.DHGroup
