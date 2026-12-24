module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Merge
public import Tamalean.Metatheory.Theory.BagCountSound

/-!
# The sum at an AC symbol: canonical, equal modulo the equations, local

For a normalizing constructor `nm` that is the sum `M.sum op u` at `op` and keeps the unit `u`:

* **Canonical sums**: a canonical term's atoms at `op` are sorted and canonical, none two of one key
  (`canon_xflat`), and a canonical term is the encoding of its atoms (`encode_xflat`); sums of
  canonical terms are canonical (`canon_sum`).
* **Faithful**: the sum is determined by what its atoms add up to (`sum_eq`), so it is commutative
  and associative (`sum_comm`, `sum_swap`), and on canonical terms has the unit `u` (`sum_unit`).
* **Sound**: `op(a, b)` equals the sum modulo equations with AC and the unit law for `op` and the
  merge's equations (`eq_sum`).
* **Local**: a layer atom of a sum is a layer atom of a summand (`layerAtoms_sum`).

The sum without a merge (`noKeys`) is the DH monoid's `mulN` (`mulN_eq_sum`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Engine.Normalization
  Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)

variable {TSig : GTermSignature} {M : Merge TSig} {E : Equations TSig} {op u : TSig.FunSym}
  {inT : TSig.FunSym → Bool} {Q : GTerm TSig → Prop}

/-! ## The atoms of a sum

On summands whose atoms are of `Q`, the atoms the merge's laws are about. -/

section Atoms

variable (hM : MergeLaws M E op u inT Q) {a b : GTerm TSig}
  (hQ : ∀ v ∈ xflat op u a ++ xflat op u b, Q v)

include hM hQ in
/-- The atoms of both summands, inserted one by one, are atoms of `op` and of `Q`. -/
theorem atoms_foldr_ins :
    ∀ v ∈ (xflat op u a ++ xflat op u b).foldr M.ins [], ACU.IsAtom op u v ∧ Q v :=
  forall_foldr_ins (P := fun v => ACU.IsAtom op u v ∧ Q v)
    (fun g f _ hg hf hm hc => ⟨hM.atom g f _ hg.2 hf.2 hm hc, hM.closed g f _ hg.2 hf.2 hm hc⟩)
    (by simp) fun w hw => ⟨by
      rcases List.mem_append.mp hw with hw | hw <;> exact ACU.isAtom_of_mem_xflat hw, hQ w hw⟩

include hM hQ in
/-- The atoms of a sum: the atoms of both summands, inserted one by one, sorted. -/
theorem xflat_sum :
    xflat op u (M.sum op u a b) =
      insertAll ((xflat op u a ++ xflat op u b).foldr M.ins []) [] := by
  refine ACU.xflat_encode fun v hv => ?_
  rcases mem_insertAll.mp hv with h | h
  · exact (atoms_foldr_ins hM hQ v h).1
  · simp at h

include hM hQ in
/-- A sum's atoms are of `Q`. -/
theorem forall_xflat_sum : ∀ v ∈ xflat op u (M.sum op u a b), Q v := by
  rw [xflat_sum hM hQ]
  intro v hv
  rcases mem_insertAll.mp hv with h | h
  · exact (atoms_foldr_ins hM hQ v h).2
  · simp at h

include hM hQ in
/-- A sum's atoms are sorted, none two of one key. -/
theorem sorted_xflat_sum :
    Sorted (xflat op u (M.sum op u a b)) ∧ NoMerge M (xflat op u (M.sum op u a b)) := by
  rw [xflat_sum hM hQ]
  exact ⟨insertAll_sorted _ sorted_nil,
    noMerge_perm (perm_insertAll_nil _).symm (noMerge_foldr hM (by simp) (by simp [NoMerge]) hQ)⟩

include hM hQ in
theorem encode_xflat_sum : encode op u (xflat op u (M.sum op u a b)) = M.sum op u a b := by
  rw [xflat_sum hM hQ]; rfl

include hM hQ in
/-- The atoms of a sum add up to the atoms of both summands. -/
theorem denEq_sum : DenEq M (xflat op u (M.sum op u a b)) (xflat op u a ++ xflat op u b) := by
  rw [xflat_sum hM hQ]
  have h := denEq_foldr hM (R := []) (by simp) hQ
  rw [List.nil_append] at h
  refine (DenEq.of_perm hM (perm_insertAll_nil _) fun v hv => ?_).trans h
  rcases mem_insertAll.mp hv with h' | h'
  · exact (atoms_foldr_ins hM hQ v h').2
  · simp at h'

end Atoms

/-! ## Canonical sums -/

/-- A canonical atom of `op`: what a merge's laws are about, for the sum at `op`. -/
abbrev CanonAtom (nm : NormConstructor TSig) (op u : TSig.FunSym) (t : GTerm TSig) : Prop :=
  Canon nm t ∧ ACU.IsAtom op u t

section Canonical

variable {nm : NormConstructor TSig} (hop : ∀ a b, nm op [a, b] = M.sum op u a b)
  (hu : nm u [] = .func u []) (hM : MergeLaws M E op u inT (CanonAtom nm op u))

include hu in
theorem canon_unit : Canon nm (.func u []) := canon_func.mpr ⟨by simp, hu⟩

include hop in
/-- A canonical `op` node is the sum. -/
theorem eq_sum_of_canon {a b : GTerm TSig} (h : Canon nm (.func op [a, b])) :
    GTerm.func op [a, b] = M.sum op u a b := by
  rw [← hop a b]; exact (canon_func.mp h).2.symm

include hop hM in
/-- **A canonical term's atoms at `op`** are sorted and canonical, and none two have one key. -/
theorem canon_xflat : ∀ t : GTerm TSig, Canon nm t →
    Sorted (xflat op u t) ∧ (∀ v ∈ xflat op u t, Canon nm v) ∧ NoMerge M (xflat op u t) := by
  intro t
  induction t using ACU.atomInduction (op := op) (u := u) with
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
      have hQ : ∀ v ∈ xflat op u a ++ xflat op u b, CanonAtom nm op u v := fun v hv =>
        ⟨(List.forall_mem_append.mpr ⟨ha.2.1, hb.2.1⟩) v hv, by
          rcases List.mem_append.mp hv with hv | hv <;> exact ACU.isAtom_of_mem_xflat hv⟩
      rw [eq_sum_of_canon hop h]
      exact ⟨(sorted_xflat_sum hM hQ).1, fun v hv => (forall_xflat_sum hM hQ v hv).1,
        (sorted_xflat_sum hM hQ).2⟩

include hop hM in
/-- The atoms of a canonical term are canonical atoms. -/
theorem canonAtom_xflat {a : GTerm TSig} (ha : Canon nm a) :
    ∀ v ∈ xflat op u a, CanonAtom nm op u v :=
  fun v hv => ⟨(canon_xflat hop hM a ha).2.1 v hv, ACU.isAtom_of_mem_xflat hv⟩

include hop hM in
/-- The atoms of two canonical terms are canonical atoms. -/
theorem canon_xflat_pair {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    ∀ v ∈ xflat op u a ++ xflat op u b, CanonAtom nm op u v :=
  List.forall_mem_append.mpr ⟨canonAtom_xflat hop hM ha, canonAtom_xflat hop hM hb⟩

include hop hM in
/-- A canonical term is the encoding of its atoms at `op`. -/
theorem encode_xflat : ∀ t : GTerm TSig, Canon nm t → encode op u (xflat op u t) = t := by
  intro t
  induction t using ACU.atomInduction (op := op) (u := u) with
  | fresh n => intro _; rw [ACU.xflat_atom (ACU.isAtom_fresh n)]; rfl
  | const s => intro _; rw [ACU.xflat_atom (ACU.isAtom_const s)]; rfl
  | unit => intro _; rw [ACU.xflat_unit]; rfl
  | other f args _ hat => intro _; rw [ACU.xflat_atom hat]; rfl
  | app a b _ _ =>
      intro h
      rw [eq_sum_of_canon hop h, encode_xflat_sum hM
        (canon_xflat_pair hop hM (canon_args h a (by simp)) (canon_args h b (by simp)))]

include hop hu in
/-- The encoding of a sorted list of canonical atoms, none two of one key, is canonical. -/
theorem canon_encode : ∀ {l : List (GTerm TSig)}, Sorted l →
    (∀ v ∈ l, Canon nm v ∧ ACU.IsAtom op u v) → NoMerge M l → Canon nm (encode op u l)
  | [], _, _, _ => canon_unit hu
  | c :: cs, hs, hl, hn => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon nm v ∧ ACU.IsAtom op u v) → NoMerge M (c :: m) →
          Canon nm (Spine.rebuild op c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm _; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm hn
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hm' : ∀ v ∈ c :: m, Canon nm v ∧ ACU.IsAtom op u v :=
              fun v hv => hm v (by simp at hv ⊢; tauto)
            have hn' : NoMerge M (c :: m) ∧ ∀ v ∈ c :: m, ¬ Mergeable M v a := by
              have := hn
              unfold NoMerge at this ⊢
              rw [← List.cons_append, List.pairwise_append] at this
              exact ⟨this.1, fun v hv => this.2.2 v hv a (by simp)⟩
            have hca := hm a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨fun q hq => ?_, ?_⟩
            · rcases List.mem_cons.mp hq with rfl | hq
              · exact ih hs'.1 hm' hn'.1
              · rw [List.mem_singleton.mp hq]; exact hca.1
            · rw [hop]
              unfold Merge.sum
              have hx : xflat op u (Spine.rebuild op c m) = c :: m :=
                ACU.xflat_encode (l := c :: m) (fun v hv => (hm' v hv).2)
              rw [hx, ACU.xflat_atom hca.2, List.cons_append, insertAll_canon (foldr_ins_perm hn),
                insertAll_of_sorted hs, ← Spine.rebuild_append_one]
              rfl
      exact key cs hs hl hn

include hop hu hM in
/-- **Sums of canonical terms are canonical.** -/
theorem canon_sum {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    Canon nm (M.sum op u a b) := by
  have hQ := canon_xflat_pair hop hM ha hb
  rw [← encode_xflat_sum hM hQ]
  refine canon_encode hop hu (sorted_xflat_sum hM hQ).1 (fun v hv => ?_)
    (sorted_xflat_sum hM hQ).2
  rw [xflat_sum hM hQ] at hv
  rcases mem_insertAll.mp hv with h | h
  · exact (atoms_foldr_ins hM hQ v h).2
  · simp at h

include hop hM in
/-- `u` is a unit of the sum on canonical terms. -/
theorem sum_unit {a : GTerm TSig} (ha : Canon nm a) : M.sum op u a (.func u []) = a := by
  have hx := canon_xflat hop hM a ha
  unfold Merge.sum
  rw [ACU.xflat_unit, List.append_nil, insertAll_canon (foldr_ins_perm hx.2.2),
    insertAll_of_sorted hx.1, encode_xflat hop hM a ha]

end Canonical

/-! ## Faithful -/

section Faithful

variable (hM : MergeLaws M E op u inT Q)

include hM in
/-- **A sum is determined by what its atoms add up to.** -/
theorem sum_eq {a b c d : GTerm TSig} (hab : ∀ v ∈ xflat op u a ++ xflat op u b, Q v)
    (hcd : ∀ v ∈ xflat op u c ++ xflat op u d, Q v)
    (h : DenEq M (xflat op u a ++ xflat op u b) (xflat op u c ++ xflat op u d)) :
    M.sum op u a b = M.sum op u c d := by
  rw [← encode_xflat_sum hM hab, ← encode_xflat_sum hM hcd,
    eq_of_denEq (sorted_xflat_sum hM hab).1 (sorted_xflat_sum hM hcd).1
      (sorted_xflat_sum hM hab).2 (sorted_xflat_sum hM hcd).2
      (((denEq_sum hM hab).trans h).trans (denEq_sum hM hcd).symm)]

variable {a b c : GTerm TSig} (ha : ∀ v ∈ xflat op u a, Q v) (hb : ∀ v ∈ xflat op u b, Q v)
  (hc : ∀ v ∈ xflat op u c, Q v)

include hM ha hb in
theorem sum_comm : M.sum op u a b = M.sum op u b a :=
  sum_eq hM (List.forall_mem_append.mpr ⟨ha, hb⟩) (List.forall_mem_append.mpr ⟨hb, ha⟩)
    (DenEq.of_perm hM List.perm_append_comm (List.forall_mem_append.mpr ⟨ha, hb⟩))

include hM ha hb hc in
/-- The reordering equation. -/
theorem sum_swap : M.sum op u (M.sum op u a b) c = M.sum op u (M.sum op u a c) b := by
  have hab := List.forall_mem_append.mpr ⟨ha, hb⟩
  have hac := List.forall_mem_append.mpr ⟨ha, hc⟩
  have hsab := forall_xflat_sum hM hab
  have hsac := forall_xflat_sum hM hac
  refine sum_eq hM (List.forall_mem_append.mpr ⟨hsab, hc⟩)
    (List.forall_mem_append.mpr ⟨hsac, hb⟩) ?_
  refine (DenEq.append hM hsab hab hc hc (denEq_sum hM hab) (DenEq.refl _)).trans ?_
  refine DenEq.trans ?_
    (DenEq.append hM hsac hac hb hb (denEq_sum hM hac) (DenEq.refl _)).symm
  refine DenEq.of_perm hM ?_ (List.forall_mem_append.mpr ⟨hab, hc⟩)
  simp only [List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

end Faithful

/-- **Two atoms with one key add up to their merge**, or the unit when they cancel. -/
theorem sum_pair {g f : GTerm TSig} (hg : ACU.IsAtom op u g) (hf : ACU.IsAtom op u f)
    (hm : Mergeable M f g) : M.sum op u g f = (M.combine f g).getD (.func u []) := by
  unfold Merge.sum
  rw [ACU.xflat_atom hg, ACU.xflat_atom hf, List.singleton_append, List.foldr_cons,
    List.foldr_cons, List.foldr_nil]
  simp only [Merge.ins, mergeable_iff.mpr hm, ite_true]
  cases M.combine f g <;> rfl

/-! ## Sound -/

section Steps

variable (hA : ACU.HasACU E op u) (hM : MergeLaws M E op u inT Q)

include hA hM in
/-- **Inserting an atom is derivable.** -/
theorem eq_ins (f : GTerm TSig) : ∀ R : List (GTerm TSig),
    EquationalEq E (encode op u (f :: R)) (encode op u (M.ins f R))
  | [] => .refl _
  | g :: gs => by
      refine (ACU.eq_encode_perm hA (List.Perm.swap g f gs)).trans ?_
      refine (ACU.eq_encode_cons hA g (f :: gs)).trans ?_
      unfold Merge.ins
      cases hm : M.mergeable g f with
      | true =>
          have hm' := mergeable_iff.mp hm
          refine (ACU.congr2 op (.refl g) (ACU.eq_encode_cons hA f gs)).trans ?_
          refine (ACU.eq_assoc hA g f _).trans ?_
          refine (ACU.congr2 op (hM.equal g f hm') (.refl _)).trans ?_
          simp only [ite_true]
          cases hc : M.combine g f with
          | some h => exact (ACU.eq_encode_cons hA h gs).symm
          | none => exact ACU.eq_unit_left hA _
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine (ACU.congr2 op (.refl g) (eq_ins f gs)).trans ?_
          exact (ACU.eq_encode_cons hA g _).symm

include hA hM in
theorem eq_foldr_ins (R : List (GTerm TSig)) : ∀ L : List (GTerm TSig),
    EquationalEq E (encode op u (R ++ L)) (encode op u (L.foldr M.ins R))
  | [] => by rw [List.append_nil, List.foldr_nil]; exact .refl _
  | m :: L => by
      refine (ACU.eq_encode_perm hA List.perm_middle).trans ?_
      refine (ACU.eq_encode_cons hA m _).trans ?_
      refine (ACU.congr2 op (.refl m) (eq_foldr_ins R L)).trans ?_
      refine (ACU.eq_encode_cons hA m _).symm.trans ?_
      rw [List.foldr_cons]
      exact eq_ins hA hM m _

include hA hM in
/-- **An `op` node equals the sum.** -/
theorem eq_sum (a b : GTerm TSig) : EquationalEq E (.func op [a, b]) (M.sum op u a b) := by
  refine (ACU.eq_encode_xflat hA _).trans ?_
  rw [ACU.xflat_app]
  refine (eq_foldr_ins hA hM [] _).trans ?_
  exact ACU.eq_encode_perm hA (perm_insertAll_nil _).symm

end Steps

/-! ## Local -/

section Layer

variable (hop : inT op = true) (hun : inT u = true)

include hop in
theorem layerAtoms_rebuild :
    ∀ (es : List (GTerm TSig)) (base v : GTerm TSig),
      v ∈ layerAtoms inT (Spine.rebuild op base es) →
        v ∈ layerAtoms inT base ∨ ∃ e ∈ es, v ∈ layerAtoms inT e
  | [], base, v, h => Or.inl (by simpa using h)
  | e :: es, base, v, h => by
      rw [Spine.rebuild_cons] at h
      rcases layerAtoms_rebuild es _ v h with h' | ⟨e', he', hv⟩
      · obtain ⟨a, ha, hv⟩ := (mem_layerAtoms_func_in hop).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hv
        · exact Or.inr ⟨a, by simp, hv⟩
      · exact Or.inr ⟨e', by simp [he'], hv⟩

include hop hun in
/-- The layer atoms of an encoding are those of its elements. -/
theorem layerAtoms_encode (l : List (GTerm TSig)) (v : GTerm TSig)
    (h : v ∈ layerAtoms inT (encode op u l)) : ∃ e ∈ l, v ∈ layerAtoms inT e := by
  match l with
  | [] =>
      simp only [encode, Tamalean.Engine.Theories.Xor.zeroT] at h
      rw [layerAtoms_func_in hun] at h
      simp at h
  | c :: cs =>
      simp only [encode] at h
      rcases layerAtoms_rebuild hop cs c v h with h' | ⟨e, he, hv⟩
      · exact ⟨c, by simp, h'⟩
      · exact ⟨e, by simp [he], hv⟩

include hop in
/-- An atom's layer atoms are layer atoms of the term it was flattened from. -/
theorem layerAtoms_of_mem_xflat :
    ∀ (t : GTerm TSig) {e v : GTerm TSig},
      e ∈ xflat op u t → v ∈ layerAtoms inT e → v ∈ layerAtoms inT t := by
  intro t
  induction t using ACU.atomInduction (op := op) (u := u) with
  | fresh n => intro e v he hv; rw [ACU.xflat_atom (ACU.isAtom_fresh n)] at he
               simp at he; subst he; exact hv
  | const s => intro e v he hv; rw [ACU.xflat_atom (ACU.isAtom_const s)] at he
               simp at he; subst he; exact hv
  | unit => intro e v he; rw [ACU.xflat_unit] at he; simp at he
  | other f args _ hat =>
      intro e v he hv
      rw [ACU.xflat_atom hat, List.mem_singleton] at he
      subst he; exact hv
  | app a b iha ihb =>
      intro e v he hv
      rw [ACU.xflat_app] at he
      rw [mem_layerAtoms_func_in hop]
      rcases List.mem_append.mp he with h | h
      · exact ⟨a, by simp, iha h hv⟩
      · exact ⟨b, by simp, ihb h hv⟩

theorem layerAtoms_ins (hM : MergeLaws M E op u inT Q) {f v : GTerm TSig} :
    ∀ {L : List (GTerm TSig)} {w : GTerm TSig}, w ∈ M.ins f L → v ∈ layerAtoms inT w →
      v ∈ layerAtoms inT f ∨ ∃ x ∈ L, v ∈ layerAtoms inT x := by
  intro L w hw hv
  rcases ins_cases f L with ⟨l₁, g, l₂, rfl, -, hm, hi⟩ | ⟨-, hi⟩
  · rw [hi] at hw
    simp only [List.mem_append] at hw
    rcases hw with (hw | hw) | hw
    · exact Or.inr ⟨w, by simp [hw], hv⟩
    · cases hc : M.combine g f with
      | none => rw [hc] at hw; cases hw
      | some h =>
          rw [hc, Option.mem_toList] at hw
          cases hw
          rcases hM.layer g f _ hm hc v hv with h' | h'
          · exact Or.inr ⟨g, by simp, h'⟩
          · exact Or.inl h'
    · exact Or.inr ⟨w, by simp [hw], hv⟩
  · rw [hi] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inr ⟨w, hw, hv⟩
    · rw [List.mem_singleton.mp hw] at hv; exact Or.inl hv

theorem layerAtoms_foldr (hM : MergeLaws M E op u inT Q) {v : GTerm TSig} (L : List (GTerm TSig)) :
    ∀ {N : List (GTerm TSig)} {w : GTerm TSig}, w ∈ N.foldr M.ins L → v ∈ layerAtoms inT w →
      (∃ x ∈ L, v ∈ layerAtoms inT x) ∨ ∃ x ∈ N, v ∈ layerAtoms inT x
  | [], w, hw, hv => Or.inl ⟨w, hw, hv⟩
  | m :: ms, w, hw, hv => by
      rw [List.foldr_cons] at hw
      rcases layerAtoms_ins hM hw hv with h | ⟨x, hx, h⟩
      · exact Or.inr ⟨m, by simp, h⟩
      · rcases layerAtoms_foldr hM L hx h with h' | ⟨x', hx', h'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨x', List.mem_cons_of_mem m hx', h'⟩

include hop hun in
/-- **A layer atom of a sum is a layer atom of a summand.** -/
theorem layerAtoms_sum (hM : MergeLaws M E op u inT Q) {a b v : GTerm TSig}
    (h : v ∈ layerAtoms inT (M.sum op u a b)) :
    v ∈ layerAtoms inT a ∨ v ∈ layerAtoms inT b := by
  obtain ⟨e, he, hv⟩ := layerAtoms_encode hop hun _ v h
  have he' : e ∈ (xflat op u a ++ xflat op u b).foldr M.ins [] := by
    rcases mem_insertAll.mp he with h' | h'
    · exact h'
    · simp at h'
  rcases layerAtoms_foldr hM _ he' hv with ⟨x, hx, -⟩ | ⟨x, hx, h'⟩
  · simp at hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (layerAtoms_of_mem_xflat hop a hx h')
    · exact Or.inr (layerAtoms_of_mem_xflat hop b hx h')

end Layer

/-! ## Without a merge -/

/-- The merge of no atoms: no atom has a key. -/
def noKeys : Merge TSig := ⟨fun _ => none, fun _ _ => none⟩

theorem not_mergeable_noKeys (g f : GTerm TSig) : ¬ Mergeable (noKeys (TSig := TSig)) g f := by
  rintro ⟨k, h, -⟩; cases h

/-- Without keys, nothing merges. -/
theorem noKeys_laws : MergeLaws (noKeys (TSig := TSig)) E op u inT Q where
  equal g f h := absurd h (not_mergeable_noKeys g f)
  closed g f _ _ _ h := absurd h (not_mergeable_noKeys g f)
  key_combine _ _ _ _ _ _ h := by cases h
  comm g f _ _ h := absurd h (not_mergeable_noKeys g f)
  assoc _ _ _ _ _ _ _ h := by cases h
  atom g f _ _ _ h := absurd h (not_mergeable_noKeys g f)
  layer g f _ h := absurd h (not_mergeable_noKeys g f)

theorem foldr_ins_noKeys (R : List (GTerm TSig)) :
    ∀ L : List (GTerm TSig), (L.foldr (noKeys (TSig := TSig)).ins R).Perm (R ++ L)
  | [] => by simp
  | b :: L => by
      rw [List.foldr_cons, ins_of_forall fun v _ => not_mergeable_noKeys v b]
      refine ((foldr_ins_noKeys R L).append_right [b]).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left R (List.perm_append_singleton b L)

/-- **The sum without a merge is the DH monoid's `mulN`.** -/
theorem mulN_eq_sum (a b : GTerm TSig) : mulN op u a b = (noKeys (TSig := TSig)).sum op u a b := by
  unfold mulN Merge.sum
  rw [insertAll_canon (foldr_ins_noKeys [] _), List.nil_append]

end Tamalean.Metatheory.Theories.SymbolNormalizer
