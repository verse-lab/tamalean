module

public import Tamalean.Engine.Theory.SymbolNormalizer
public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theory.Canon
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theory.SpineSpec
public import Tamalean.Metatheory.Theory.SortedInsertSound
public import Tamalean.Metatheory.Theory.BagCountSound
import Tamalean.Metatheory.Theory.TermOrderSound

/-!
# An abelian group's normal forms, for any normalizing constructor

Lankford normal forms (`DHGroup.gmul`, `DHGroup.ginv`), for a normalizing constructor `nm` that is
`gmul` at a binary `mult`, `ginv` at a unary `inv`, and leaves the constant `one` alone:

* products and inverses of normal forms are normal (`canon_gmul`, `canon_ginv`), and two normal
  forms with the same coefficients are equal (`canon_ext_coef`);
* normal forms are AC-normal for `mult` (`group_acCanon`);
* neither the product nor the inverse brings in a layer atom (`layerAtoms_gmul`,
  `layerAtoms_ginv`);
* AC and Lankford's equations (`lankford`, the group's axioms among them) have one normal form on
  both sides (`agree_groupAC`, `agree_group`); AC and the axioms (`SymbolNorm.groupEquations`) give
  the laws the group's steps use (`hasGroup_of_mem`).

The steps themselves, which do not depend on `nm`, are `DHGroup.Signed`'s.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Theories.DHGroup Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted Tamalean.Metatheory.Spine
  Tamalean.Engine.Spine
open Tamalean.Engine.Theories.Xor (xflat encode)
open GTermPattern (x y z)

variable {TSig : GTermSignature} {nm : NormConstructor TSig} {mult inv one : TSig.FunSym}

/-! ## Canonical terms -/

variable (nm mult inv one) in
/-- A signed bag of canonical group atoms. -/
def CanonBag (X : SBag TSig) : Prop :=
  ∀ v, InBag v X → Canon nm v ∧ IsGAtom mult inv one v

namespace CanonBag

theorem left {X : SBag TSig} (h : CanonBag nm mult inv one X) :
    ∀ v ∈ X.1, Canon nm v ∧ IsGAtom mult inv one v :=
  fun v hv => h v (Or.inl hv)

theorem right {X : SBag TSig} (h : CanonBag nm mult inv one X) :
    ∀ v ∈ X.2, Canon nm v ∧ IsGAtom mult inv one v :=
  fun v hv => h v (Or.inr hv)

theorem nfPair {X : SBag TSig} (h : CanonBag nm mult inv one X) :
    CanonBag nm mult inv one (Engine.Theories.DHGroup.nfPair X) :=
  fun v hv => h v (mem_nfPair hv)

theorem gadd {X Y : SBag TSig} (hX : CanonBag nm mult inv one X)
    (hY : CanonBag nm mult inv one Y) :
    CanonBag nm mult inv one (Engine.Theories.DHGroup.gadd X Y) := by
  intro v hv
  rcases inBag_gadd hv with h | h
  · exact hX v h
  · exact hY v h

theorem swap {X : SBag TSig} (hX : CanonBag nm mult inv one X) :
    CanonBag nm mult inv one X.swap :=
  fun v hv => hX v (Or.symm hv)

end CanonBag

section Canonical

/-- A set of signed bags closed under dropping atoms on either side, in any order. -/
def SubClosed (G : SBag TSig → Prop) : Prop :=
  ∀ X Y : SBag TSig, G X → (∃ l : List (GTerm TSig), l.Perm Y.1 ∧ l.Sublist X.1) →
    (∃ l : List (GTerm TSig), l.Perm Y.2 ∧ l.Sublist X.2) → G Y

theorem cancelCommon_sublist : ∀ P Q : List (GTerm TSig),
    (cancelCommon P Q).1.Sublist P ∧ (cancelCommon P Q).2.Sublist Q
  | [], Q => ⟨List.nil_sublist _, List.Sublist.refl Q⟩
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · simp only [cancelCommon, ite_eq_left hp]
        have ih := cancelCommon_sublist ps (Q.erase p)
        exact ⟨ih.1.cons p, ih.2.trans (List.erase_sublist)⟩
      · simp only [cancelCommon, ite_eq_right hp]
        have ih := cancelCommon_sublist ps Q
        exact ⟨ih.1.cons_cons p, ih.2⟩

theorem SubClosed.nfPair {G : SBag TSig → Prop} (hG : SubClosed G) {X : SBag TSig} (h : G X) :
    G (Engine.Theories.DHGroup.nfPair X) :=
  hG X _ h ⟨_, (Sorted.perm_insertAll_nil _).symm, (cancelCommon_sublist X.1 X.2).1⟩
    ⟨_, (Sorted.perm_insertAll_nil _).symm, (cancelCommon_sublist X.1 X.2).2⟩

theorem SubClosed.sub {G : SBag TSig → Prop} (hG : SubClosed G) {X Y : SBag TSig} (h : G X)
    (h₁ : Y.1.Sublist X.1) (h₂ : Y.2.Sublist X.2) : G Y :=
  hG X Y h ⟨_, .refl _, h₁⟩ ⟨_, .refl _, h₂⟩

theorem subClosed_true : SubClosed (TSig := TSig) fun _ => True := fun _ _ _ _ _ => trivial

/-! The canonical forms of a normalizing constructor that computes the group on the bags of `G`
(`hmG`, `hiG`), and on two canonical terms the normal form of some canonical bag of `G` (`hmul`,
`hinv`); without a merge, every bag. -/

variable {G : SBag TSig → Prop} (hG : SubClosed G)
  (hmG : ∀ a b, G (gadd (gflat mult inv one a) (gflat mult inv one b)) →
    nm mult [a, b] = gmul mult inv one a b)
  (hiG : ∀ a, G (gflat mult inv one a).swap → nm inv [a] = ginv mult inv one a)
  (hGq : ∀ Q, G ([], Q) → G (Q, []))
  (ho : nm one [] = .func one [])

include ho in
theorem canon_groupUnit : Canon nm (.func one [] : GTerm TSig) := canon_func.mpr ⟨by simp, ho⟩

include hG hmG ho in
/-- **The comb criterion**: the comb of a sorted list of canonical group atoms is canonical. -/
theorem canon_groupEncodeG : ∀ {P : List (GTerm TSig)}, Sorted P →
    (∀ v ∈ P, Canon nm v ∧ IsGAtom mult inv one v) → G (P, []) → Canon nm (encode mult one P)
  | [], _, _, _ => canon_groupUnit ho
  | c :: cs, hs, hl, hgd => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon nm v ∧ IsGAtom mult inv one v) → G (c :: m, []) →
          Canon nm (Spine.rebuild mult c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm _; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm' hg
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hsub : (c :: m).Sublist (c :: (m ++ [a])) :=
              (List.sublist_append_left m [a]).cons_cons c
            have hm'' : ∀ v ∈ c :: m, Canon nm v ∧ IsGAtom mult inv one v :=
              fun v hv => hm' v (hsub.subset hv)
            have hR : Canon nm (Spine.rebuild mult c m) :=
              ih hs'.1 hm'' (hG.sub hg hsub (List.Sublist.refl _))
            have hca := hm' a (by simp)
            have hbag : gadd (gflat mult inv one (Spine.rebuild mult c m)) (gflat mult inv one a) =
                ((c :: m) ++ [a], []) := by
              rw [show Spine.rebuild mult c m = genc mult inv one (c :: m) [] from rfl,
                gflat_genc (fun v hv => (hm'' v hv).2) (by simp), gflat_atom hca.2]
              simp [Engine.Theories.DHGroup.gadd]
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with h' | h'
              · rw [h']; exact hR
              · rw [List.mem_singleton.mp h']; exact hca.1
            · rw [hmG _ _ (by rw [hbag, List.cons_append]; exact hg)]
              calc gmul mult inv one (Spine.rebuild mult c m) a
                  = gNF mult inv one ((c :: m) ++ [a], []) := by rw [gmul, hbag]
                _ = genc mult inv one ((c :: m) ++ [a]) [] :=
                    gNF_of_reduced (reduced_of_sorted_nil (by rw [List.cons_append]; exact hs))
                _ = GTerm.func mult [Spine.rebuild mult c m, a] := by
                    rw [genc_def, gList_nil]
                    exact encode_append_one (by simp) a
      exact key cs hs hl hgd

include hG hmG hiG hGq ho in
/-- The inverse element `inv(comb Q)` of a nonempty sorted list of canonical atoms is canonical,
and its signed bag is `([], Q)`. -/
theorem canon_invCombG {q : GTerm TSig} {qs : List (GTerm TSig)} (hs : Sorted (q :: qs))
    (hl : ∀ v ∈ q :: qs, Canon nm v ∧ IsGAtom mult inv one v) (hgd : G ([], q :: qs)) :
    Canon nm (.func inv [encode mult one (q :: qs)]) ∧
      gflat mult inv one (.func inv [encode mult one (q :: qs)]) = ([], q :: qs) := by
  have hf : gflat mult inv one (encode mult one (q :: qs)) = (q :: qs, []) :=
    gflat_encode_atoms (fun v hv => (hl v hv).2)
  have hg : gflat mult inv one (.func inv [encode mult one (q :: qs)]) = ([], q :: qs) := by
    rw [gflat_inv, hf]; rfl
  refine ⟨?_, hg⟩
  rw [canon_func]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact canon_groupEncodeG hG hmG ho hs hl (hGq _ hgd)
  · rw [hiG _ (by rw [hf]; exact hgd), ginv, hf]
    have hr : Reduced (([], q :: qs) : SBag TSig) :=
      { sorted₁ := sorted_nil, sorted₂ := hs, disjoint := fun _ => Or.inl rfl }
    show gNF mult inv one ([], q :: qs) = _
    rw [gNF_of_reduced hr]
    rfl

include hG hmG hiG hGq ho in
/-- **The Lankford criterion**: the Lankford normal form of a reduced bag of `G` of canonical
group atoms is canonical.  Induction along the numerator comb: every partial comb is itself the
normal form of a reduced bag, so `gmul` fixes each `mult` node. -/
theorem canon_gencG {P Q : List (GTerm TSig)} (hr : Reduced (P, Q))
    (hc : CanonBag nm mult inv one (P, Q)) (hgd : G (P, Q)) :
    Canon nm (genc mult inv one P Q) := by
  match Q, hr, hc, hgd with
  | [], hr, hc, hgd => exact canon_groupEncodeG hG hmG ho hr.sorted₁ hc.left hgd
  | q :: qs, hr, hc, hgd =>
      obtain ⟨hinv, hgi⟩ := canon_invCombG hG hmG hiG hGq ho hr.sorted₂ hc.right
        (hG.sub hgd (List.nil_sublist _) (List.Sublist.refl _))
      have key : ∀ P : List (GTerm TSig), Reduced (P, q :: qs) →
          CanonBag nm mult inv one (P, q :: qs) → G (P, q :: qs) →
          Canon nm (genc mult inv one P (q :: qs)) := by
        intro P
        induction P using Spine.snocRec with
        | nil => intro _ _ _; exact hinv
        | snoc m a ih =>
            intro hr hc hgd
            have hs := (sorted_append_one (l := m) (a := a)).mp hr.sorted₁
            have hr' : Reduced ((m, q :: qs) : SBag TSig) :=
              { sorted₁ := hs.1, sorted₂ := hr.sorted₂,
                disjoint := fun x => by
                  have := hr.disjoint x
                  simp only [List.count_append] at this
                  simp only
                  omega }
            have hc' : CanonBag nm mult inv one ((m, q :: qs) : SBag TSig) := by
              intro v hv
              rcases hv with hv | hv
              · exact hc v (Or.inl (List.mem_append_left _ hv))
              · exact hc v (Or.inr hv)
            have hg' : G (m, q :: qs) :=
              hG.sub hgd (List.sublist_append_left m [a]) (List.Sublist.refl _)
            have hca : Canon nm a ∧ IsGAtom mult inv one a := hc a (Or.inl (by simp))
            have hPat : ∀ v ∈ m ++ [a], IsGAtom mult inv one v :=
              fun v hv => (hc v (Or.inl hv)).2
            have hQat : ∀ v ∈ q :: qs, IsGAtom mult inv one v :=
              fun v hv => (hc v (Or.inr hv)).2
            -- the product of the numerator bag `(m ++ [a], Q)` is this very normal form
            have hprod : gNF mult inv one (m ++ [a], q :: qs) =
                genc mult inv one (m ++ [a]) (q :: qs) := gNF_of_reduced hr
            rw [genc_def, gList_cons]
            by_cases hle : TermOrder.le (.func inv [encode mult one (q :: qs)]) a = true
            · -- the inverse element sorts before `a`: the last node multiplies by `a`
              rw [sortedInsert_append_of_le hle, encode_append_one (sortedInsert_ne_nil _ _),
                canon_func]
              have hIH := ih hr' hc' hg'
              rw [genc_def, gList_cons] at hIH
              have hadd : gadd (gflat mult inv one (genc mult inv one m (q :: qs)))
                  (gflat mult inv one a) = (m ++ [a], q :: qs) := by
                rw [gflat_genc (fun v hv => hPat v (List.mem_append_left _ hv)) hQat,
                  gflat_atom hca.2]
                simp [Engine.Theories.DHGroup.gadd]
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with h' | h'
                · rw [h']; exact hIH
                · rw [List.mem_singleton.mp h']; exact hca.1
              · rw [← gList_cons, ← genc_def, hmG _ _ (by rw [hadd]; exact hgd), gmul, hadd,
                  hprod, genc_def, gList_cons, sortedInsert_append_of_le hle,
                  encode_append_one (sortedInsert_ne_nil _ _)]
                rfl
            · -- the inverse element sorts last: the last node multiplies by it
              have hgt : ∀ y ∈ m ++ [a],
                  TermOrder.le (.func inv [encode mult one (q :: qs)]) y = false := by
                intro y hy
                by_contra hy'
                have hy'' : TermOrder.le (.func inv [encode mult one (q :: qs)]) y = true := by
                  simpa using hy'
                have hya : TermOrder.le y a = true := by
                  rcases List.mem_append.mp hy with h' | h'
                  · exact hs.2 y h'
                  · rw [List.mem_singleton.mp h']; exact TermOrder.le_refl a
                exact hle (TermOrder.le_trans hy'' hya)
              rw [sortedInsert_of_forall_not_le hgt, encode_append_one (by simp), canon_func]
              have hN : Canon nm (encode mult one (m ++ [a])) :=
                canon_groupEncodeG hG hmG ho hr.sorted₁ (fun v hv => hc v (Or.inl hv))
                  (hG.sub hgd (List.Sublist.refl _) (List.nil_sublist _))
              have hadd : gadd (gflat mult inv one (encode mult one (m ++ [a])))
                  (gflat mult inv one (.func inv [encode mult one (q :: qs)])) =
                    (m ++ [a], q :: qs) := by
                rw [gflat_encode_atoms hPat, hgi]
                simp [Engine.Theories.DHGroup.gadd]
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with h' | h'
                · rw [h']; exact hN
                · rw [List.mem_singleton.mp h']; exact hinv
              · rw [hmG _ _ (by rw [hadd]; exact hgd), gmul, hadd, hprod, genc_def, gList_cons,
                  sortedInsert_of_forall_not_le hgt, encode_append_one (by simp)]
      exact key P hr hc hgd

include hG hmG hiG hGq ho in
/-- The normal form of a bag of `G` of canonical atoms is canonical. -/
theorem canon_gNFG {X : SBag TSig} (hX : CanonBag nm mult inv one X) (hgd : G X) :
    Canon nm (gNF mult inv one X) := by
  rw [gNF_def]
  exact canon_gencG hG hmG hiG hGq ho (reduced_nfPair X) hX.nfPair (hG.nfPair hgd)

variable (hmul : ∀ a b, CanonBag nm mult inv one (gflat mult inv one a) →
    CanonBag nm mult inv one (gflat mult inv one b) → G (gflat mult inv one a) →
    G (gflat mult inv one b) →
    ∃ Y, nm mult [a, b] = gNF mult inv one Y ∧ CanonBag nm mult inv one Y ∧ G Y)
  (hinv : ∀ a, CanonBag nm mult inv one (gflat mult inv one a) → G (gflat mult inv one a) →
    ∃ Y, nm inv [a] = gNF mult inv one Y ∧ CanonBag nm mult inv one Y ∧ G Y)
  (hG1 : ∀ t, G ([t], []))

include hG hmul hinv hG1 in
/-- **The group invariant**: a canonical term's signed bag holds canonical group atoms, is
reduced and of `G`, and encodes the term. -/
theorem canon_gflatG : ∀ t : GTerm TSig, Canon nm t →
    CanonBag nm mult inv one (gflat mult inv one t) ∧ Reduced (gflat mult inv one t) ∧
      G (gflat mult inv one t) ∧
      genc mult inv one (gflat mult inv one t).1 (gflat mult inv one t).2 = t := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      intro h
      have hargs := (canon_func.mp h).1
      have ha := iha (hargs a (by simp))
      have hb := ihb (hargs b (by simp))
      obtain ⟨Y, hY, hYc, hYg⟩ := hmul a b ha.1 hb.1 ha.2.2.1 hb.2.2.1
      have hfix : gNF mult inv one Y = .func mult [a, b] := by
        rw [← hY]; exact (canon_func.mp h).2
      have e : gflat mult inv one (.func mult [a, b]) = Engine.Theories.DHGroup.nfPair Y := by
        rw [← hfix]
        exact gflat_gNF fun v hv => (hYc v hv).2
      rw [e]
      exact ⟨hYc.nfPair, reduced_nfPair _, hG.nfPair hYg, hfix⟩
  | neg a iha =>
      intro h
      have hargs := (canon_func.mp h).1
      have ha := iha (hargs a (by simp))
      obtain ⟨Y, hY, hYc, hYg⟩ := hinv a ha.1 ha.2.2.1
      have hfix : gNF mult inv one Y = .func inv [a] := by
        rw [← hY]; exact (canon_func.mp h).2
      have e : gflat mult inv one (.func inv [a]) = Engine.Theories.DHGroup.nfPair Y := by
        rw [← hfix]
        exact gflat_gNF fun v hv => (hYc v hv).2
      rw [e]
      exact ⟨hYc.nfPair, reduced_nfPair _, hG.nfPair hYg, hfix⟩
  | unit =>
      intro _
      rw [gflat_one]
      exact ⟨fun v hv => by simp [InBag] at hv,
        { sorted₁ := sorted_nil, sorted₂ := sorted_nil, disjoint := fun _ => Or.inl rfl },
        hG.sub (hG1 (.const "")) (List.nil_sublist _) (List.nil_sublist _), rfl⟩
  | atom t ht =>
      intro h
      rw [gflat_atom ht]
      refine ⟨?_, ?_, hG1 t, rfl⟩
      · intro v hv
        rcases hv with hv | hv
        · rw [List.mem_singleton.mp hv]; exact ⟨h, ht⟩
        · simp at hv
      · exact { sorted₁ := by simp [Sorted], sorted₂ := sorted_nil,
                disjoint := fun _ => Or.inr rfl }

include hG hmul hinv hG1 in
/-- A canonical term is the normal form of its own signed bag. -/
theorem gNF_gflat_of_canonG {t : GTerm TSig} (h : Canon nm t) :
    gNF mult inv one (gflat mult inv one t) = t := by
  obtain ⟨-, hr, -, he⟩ := canon_gflatG hG hmul hinv hG1 t h
  rw [gNF_of_reduced hr, he]

include hG hmG hiG hGq ho hmul hinv hG1 in
/-- Products of canonical terms are canonical. -/
theorem canon_mulG {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    Canon nm (nm mult [a, b]) := by
  obtain ⟨ha₁, -, ha₂, -⟩ := canon_gflatG hG hmul hinv hG1 a ha
  obtain ⟨hb₁, -, hb₂, -⟩ := canon_gflatG hG hmul hinv hG1 b hb
  obtain ⟨Y, hY, hYc, hYg⟩ := hmul a b ha₁ hb₁ ha₂ hb₂
  rw [hY]
  exact canon_gNFG hG hmG hiG hGq ho hYc hYg

include hG hmG hiG hGq ho hmul hinv hG1 in
/-- Inverses of canonical terms are canonical. -/
theorem canon_invG {a : GTerm TSig} (ha : Canon nm a) : Canon nm (nm inv [a]) := by
  obtain ⟨ha₁, -, ha₂, -⟩ := canon_gflatG hG hmul hinv hG1 a ha
  obtain ⟨Y, hY, hYc, hYg⟩ := hinv a ha₁ ha₂
  rw [hY]
  exact canon_gNFG hG hmG hiG hGq ho hYc hYg

include hG hmul hinv hG1 in
/-- Canonical terms are AC-canonical for `mult`: a canonical term is the comb of the sorted list
`gList` of its `mult`-atoms. -/
theorem group_acCanonG (t : GTerm TSig) (h : Canon nm t) :
    AC.Canon (AC.acSpec₁ mult) t := by
  refine (ACU.canon_ac (op := mult) (u := one) (C := Canon nm)
    (fun _ _ hc => canon_args hc) ?_ ?_ t h).1
  · intro t ht
    obtain ⟨hcb, hr, -, he⟩ := canon_gflatG hG hmul hinv hG1 t ht
    rw [← he, xflat_genc (fun v hv => (hcb.left v hv).2)]
    exact gList_sorted hr.sorted₁ _
  · intro t ht
    obtain ⟨hcb, _, -, he⟩ := canon_gflatG hG hmul hinv hG1 t ht
    rw [← he, xflat_genc (fun v hv => (hcb.left v hv).2)]
    rfl

end Canonical

/-! ### Without a merge: every bag -/

section Plain

variable (hm : ∀ a b, nm mult [a, b] = gmul mult inv one a b)
  (hi : ∀ a, nm inv [a] = ginv mult inv one a) (ho : nm one [] = .func one [])

include ho hm in
theorem canon_groupEncode {P : List (GTerm TSig)} (hs : Sorted P)
    (hl : ∀ v ∈ P, Canon nm v ∧ IsGAtom mult inv one v) : Canon nm (encode mult one P) :=
  canon_groupEncodeG subClosed_true (fun a b _ => hm a b) ho hs hl trivial

include hm hi ho in
theorem canon_genc {P Q : List (GTerm TSig)} (hr : Reduced (P, Q))
    (hc : CanonBag nm mult inv one (P, Q)) : Canon nm (genc mult inv one P Q) :=
  canon_gencG subClosed_true (fun a b _ => hm a b) (fun a _ => hi a) (fun _ _ => trivial) ho hr hc
    trivial

include hm hi ho in
/-- The normal form of a bag of canonical atoms is canonical. -/
theorem canon_gNF {X : SBag TSig} (hX : CanonBag nm mult inv one X) :
    Canon nm (gNF mult inv one X) :=
  canon_gNFG subClosed_true (fun a b _ => hm a b) (fun a _ => hi a) (fun _ _ => trivial) ho hX
    trivial

include hm hi in
/-- **The group invariant**: a canonical term's signed bag holds canonical group atoms, is
reduced, and encodes the term. -/
theorem canon_gflat (t : GTerm TSig) (h : Canon nm t) :
    CanonBag nm mult inv one (gflat mult inv one t) ∧ Reduced (gflat mult inv one t) ∧
      genc mult inv one (gflat mult inv one t).1 (gflat mult inv one t).2 = t :=
  have H := canon_gflatG subClosed_true (fun a b ha hb _ _ => ⟨_, hm a b, ha.gadd hb, trivial⟩)
    (fun a ha _ => ⟨_, hi a, ha.swap, trivial⟩) (fun _ => trivial) t h
  ⟨H.1, H.2.1, H.2.2.2⟩

include hm hi in
/-- A canonical term is the normal form of its own signed bag. -/
theorem gNF_gflat_of_canon {t : GTerm TSig} (h : Canon nm t) :
    gNF mult inv one (gflat mult inv one t) = t := by
  rw [gNF_of_reduced (canon_gflat hm hi t h).2.1]
  exact (canon_gflat hm hi t h).2.2

include hm hi in
/-- **Canonical extensionality**: two canonical terms with the same integer coefficient for
every atom are equal. -/
theorem canon_ext_coef {s t : GTerm TSig} (hs : Canon nm s) (ht : Canon nm t)
    (h : ∀ x, coef mult inv one x s = coef mult inv one x t) : s = t := by
  obtain ⟨_, hrs, hes⟩ := canon_gflat hm hi s hs
  obtain ⟨_, hrt, het⟩ := canon_gflat hm hi t ht
  rw [← hes, ← het, hrs.ext hrt h]

include hm hi ho in
/-- Products of canonical terms are canonical. -/
theorem canon_gmul {a b : GTerm TSig} (ha : Canon nm a) (hb : Canon nm b) :
    Canon nm (gmul mult inv one a b) :=
  canon_gNF hm hi ho ((canon_gflat hm hi a ha).1.gadd (canon_gflat hm hi b hb).1)

include hm hi ho in
/-- Inverses of canonical terms are canonical. -/
theorem canon_ginv {a : GTerm TSig} (ha : Canon nm a) : Canon nm (ginv mult inv one a) :=
  canon_gNF hm hi ho (canon_gflat hm hi a ha).1.swap

include hm hi in
/-- `one` is a two-sided unit of `gmul` on canonical terms. -/
theorem gmul_one_left_of_canon {a : GTerm TSig} (ha : Canon nm a) :
    gmul mult inv one (.func one []) a = a := by
  rw [gmul_one_left, gNF_gflat_of_canon hm hi ha]

include hm hi in
theorem gmul_one_right_of_canon {a : GTerm TSig} (ha : Canon nm a) :
    gmul mult inv one a (.func one []) = a := by
  rw [gmul_one_right, gNF_gflat_of_canon hm hi ha]

include hm hi in
/-- Canonical terms are AC-canonical for `mult`. -/
theorem group_acCanon (t : GTerm TSig) (h : Canon nm t) : AC.Canon (AC.acSpec₁ mult) t :=
  group_acCanonG subClosed_true (fun a b ha hb _ _ => ⟨_, hm a b, ha.gadd hb, trivial⟩)
    (fun a ha _ => ⟨_, hi a, ha.swap, trivial⟩) (fun _ => trivial) t h

end Plain

/-! ## Layer atoms -/

section Atoms

variable {inT : TSig.FunSym → Bool} (hmT : inT mult = true) (hiT : inT inv = true)
  (hoT : inT one = true)

include hmT in
/-- The atoms of a `mult`-comb are the atoms of its base and elements. -/
theorem layerAtoms_rebuild_mult : ∀ (es : List (GTerm TSig)) (base u : GTerm TSig),
    u ∈ layerAtoms inT (rebuild mult base es) →
      u ∈ layerAtoms inT base ∨ ∃ e ∈ es, u ∈ layerAtoms inT e
  | [], base, u, h => Or.inl (by simpa using h)
  | e :: es, base, u, h => by
      rw [rebuild_cons] at h
      rcases layerAtoms_rebuild_mult es _ u h with h' | ⟨e', he', hu⟩
      · obtain ⟨a, ha, hu⟩ := (mem_layerAtoms_func_in hmT).mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact Or.inl hu
        · exact Or.inr ⟨a, by simp, hu⟩
      · exact Or.inr ⟨e', by simp [he'], hu⟩

include hmT hoT in
/-- The atoms of an encoding are the atoms of its elements. -/
theorem layerAtoms_encode_mult (l : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ layerAtoms inT (encode mult one l)) : ∃ e ∈ l, u ∈ layerAtoms inT e := by
  match l with
  | [] =>
      simp only [encode, Engine.Theories.Xor.zeroT] at h
      rw [layerAtoms_func_in hoT] at h
      simp at h
  | c :: cs =>
      simp only [encode] at h
      rcases layerAtoms_rebuild_mult hmT cs c u h with h' | ⟨e, he, hu⟩
      · exact ⟨c, by simp, h'⟩
      · exact ⟨e, by simp [he], hu⟩

include hmT hiT hoT in
/-- The atoms of a Lankford normal form are atoms of the bag's elements: through the numerator
comb, and through `inv` of the denominator comb. -/
theorem layerAtoms_genc (P Q : List (GTerm TSig)) (u : GTerm TSig)
    (h : u ∈ layerAtoms inT (genc mult inv one P Q)) :
    ∃ v, InBag v (P, Q) ∧ u ∈ layerAtoms inT v := by
  rw [genc_def] at h
  obtain ⟨e, he, hu⟩ := layerAtoms_encode_mult hmT hoT _ u h
  match Q, he with
  | [], he => exact ⟨e, Or.inl (by simpa using he), hu⟩
  | q :: qs, he =>
      rw [gList_cons] at he
      rcases sortedInsert_mem he with rfl | he'
      · obtain ⟨a, ha, hu'⟩ := (mem_layerAtoms_func_in hiT).mp hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        obtain ⟨e', he', hue'⟩ := layerAtoms_encode_mult hmT hoT _ u hu'
        exact ⟨e', Or.inr he', hue'⟩
      · exact ⟨e, Or.inl he', hu⟩

include hmT hiT hoT in
/-- …and of the normal form of a signed bag: cancellation only removes atoms. -/
theorem layerAtoms_gNF (X : SBag TSig) (u : GTerm TSig)
    (h : u ∈ layerAtoms inT (gNF mult inv one X)) : ∃ v, InBag v X ∧ u ∈ layerAtoms inT v := by
  rw [gNF_def] at h
  obtain ⟨v, hv, hu⟩ := layerAtoms_genc hmT hiT hoT _ _ u h
  exact ⟨v, mem_nfPair hv, hu⟩

include hmT hiT in
/-- The signed atoms of a term keep their layer position: a layer atom of a signed atom of `t`
is a layer atom of `t`. -/
theorem layerAtoms_of_gflat : ∀ (t v u : GTerm TSig), InBag v (gflat mult inv one t) →
    u ∈ layerAtoms inT v → u ∈ layerAtoms inT t := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      intro v u hv hu
      rw [gflat_mult] at hv
      refine (mem_layerAtoms_func_in hmT).mpr ?_
      rcases inBag_gadd hv with h | h
      · exact ⟨a, by simp, iha v u h hu⟩
      · exact ⟨b, by simp, ihb v u h hu⟩
  | neg a iha =>
      intro v u hv hu
      rw [gflat_inv] at hv
      refine (mem_layerAtoms_func_in hiT).mpr ?_
      exact ⟨a, by simp, iha v u hv.symm hu⟩
  | unit => intro v u hv; rw [gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v u hv hu
      rw [gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv] at hu; exact hu
      · simp at hv

include hmT hiT hoT in
/-- The group product never brings in an atom. -/
theorem layerAtoms_gmul {a b u : GTerm TSig}
    (h : u ∈ layerAtoms inT (gmul mult inv one a b)) :
    u ∈ layerAtoms inT a ∨ u ∈ layerAtoms inT b := by
  unfold gmul at h
  obtain ⟨v, hv, hu⟩ := layerAtoms_gNF hmT hiT hoT _ u h
  rcases inBag_gadd hv with hv | hv
  · exact Or.inl (layerAtoms_of_gflat hmT hiT a v u hv hu)
  · exact Or.inr (layerAtoms_of_gflat hmT hiT b v u hv hu)

include hmT hiT hoT in
/-- The group inverse never brings in an atom. -/
theorem layerAtoms_ginv {a u : GTerm TSig} (h : u ∈ layerAtoms inT (ginv mult inv one a)) :
    u ∈ layerAtoms inT a := by
  unfold ginv at h
  obtain ⟨v, hv, hu⟩ := layerAtoms_gNF hmT hiT hoT _ u h
  exact layerAtoms_of_gflat hmT hiT a v u hv.symm hu

end Atoms

/-! ## The group's equations -/

section Equations

variable {E : Equations TSig}

/-- **The group laws the steps use** (`HasGroup`), from AC of `mult` and the group's axioms
among `E`. -/
theorem hasGroup_of_mem (hac : (AC.acSpec₁ mult).equations ⊆ E)
    (hE : ∀ e ∈ SymbolNorm.groupEquations mult inv one, e ∈ E) : HasGroup E mult inv one :=
  .ofAxioms { ac := hac, unit := hE _ (by simp [SymbolNorm.groupEquations,
      SymbolNorm.unitEquation, ACU.unitEq, x]) }
    fun a => by
      have h := EquationalEq.equation (hE (.func mult [x, .func inv [x]], .func one [])
        (by simp [SymbolNorm.groupEquations])) (fun _ => a)
      simpa using h

variable (mult inv one) in
/-- An abelian group's equations besides AC in Lankford's presentation (Tamarin's Diffie–Hellman
rules 4 to 13), the axioms among them. -/
def lankford : Equations TSig :=
  [ (.func inv [.func inv [x]], x),
    (.func inv [.func one []], .func one []),
    (.func inv [.func mult [x, .func inv [y]]], .func mult [y, .func inv [x]]),
    (.func mult [.func mult [x, y], .func inv [x]], y),
    (.func mult [x, .func inv [x]], .func one []),
    (.func mult [x, .func one []], x),
    (.func mult [.func mult [x, y], .func inv [.func mult [x, z]]], .func mult [y, .func inv [z]]),
    (.func mult [x, .func inv [.func mult [x, y]]], .func inv [y]),
    (.func mult [.func mult [x, .func inv [y]], .func inv [z]],
      .func mult [x, .func inv [.func mult [y, z]]]),
    (.func mult [.func inv [x], .func inv [y]], .func inv [.func mult [x, y]]) ]

theorem groupEquations_sub_lankford {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ SymbolNorm.groupEquations mult inv one) : e ∈ lankford mult inv one := by
  simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [lankford]

variable (hm : ∀ a b, nm mult [a, b] = gmul mult inv one a b)
  (hi : ∀ a, nm inv [a] = ginv mult inv one a) (ho : nm one [] = .func one [])
  (htop : TopCanon nm)

include hm hi htop in
/-- AC of `mult` has one normal form on both sides: both have the same coefficients. -/
theorem agree_groupAC {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ (⟨mult⟩ : AC.SpineDecl TSig).equations) (σ : TermValuation TSig) :
    norm nm (e.1.eval σ) = norm nm (e.2.eval σ) := by
  refine canon_ext_coef hm hi (canon_norm htop _) (canon_norm htop _) fun v => ?_
  simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, hm, coef_gmul] <;> omega

include hm hi ho htop in
/-- Each of Lankford's equations has one normal form on both sides. -/
theorem agree_group {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ lankford mult inv one) (σ : TermValuation TSig) :
    norm nm (e.1.eval σ) = norm nm (e.2.eval σ) := by
  refine canon_ext_coef hm hi (canon_norm htop _) (canon_norm htop _) fun v => ?_
  simp only [lankford, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, hm, hi, ho, coef_gmul, coef_ginv, coef_one] <;> omega

end Equations

end Tamalean.Metatheory.Theories.SymbolNormalizer
