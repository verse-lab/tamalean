module

public import Tamalean.Engine.Theory.ExpRingNormalize
public import Tamalean.Metatheory.Theories.DHGroup.Signed
public import Tamalean.Metatheory.Theory.Canon
public import Tamalean.Metatheory.Theory.SortedInsertSound
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.TermOrderSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The exponent ring: its normal forms

What the normal forms of `ExpRing.top` look like, and that `top` returns one
(`NormalizerCert.output_normal`, `top_output_normal`).

* §1 — the shape of `top`.
* §2 — **canonical Lankford forms, for any constructor** whose `add` and `neg` nodes are DH-group's
  signed-bag operations at `(add, neg, zero)` (`canon_genc`): the Lankford normal form of a reduced
  signed bag of canonical atoms has every node a fixed point of the constructor.  The DH group proves
  the same for its own constructor (`DHGroup.canon_genc`); these are stated with the generic
  predicate `Normalization.Canon`.
* §3 — **polynomial normal forms** (`IsPoly`): the Lankford normal form at `(add, neg, zero)` of a
  reduced signed bag of monomials (`IsMono`), a monomial being the sorted `mult`-comb of ring atoms
  (`IsRAtom`, canonical terms headed by none of the five symbols).  `top` maps polynomial normal
  forms to polynomial normal forms (`isPoly_top`), every normal form is one (`isPoly_norm`), and
  every polynomial normal form is canonical (`canon_of_isPoly`).
-/

namespace Tamalean.Spec.Theories.DHModule.ExpRing

open Tamalean.Metatheory.Theories Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gNF gmul ginv genc gList nfPair cancelCommon)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom InBag Reduced)
open Tamalean.Engine.Theories.DHMonoid (mulN)
variable {TSig : GTermSignature}

/-! ## §0  Distinctness -/

namespace Symbols

variable (S : Symbols TSig)

private theorem distinct' : S.add ≠ S.neg ∧ S.add ≠ S.zero ∧ S.add ≠ S.mult ∧
    S.add ≠ S.one ∧ S.neg ≠ S.zero ∧ S.neg ≠ S.mult ∧ S.neg ≠ S.one ∧
    S.zero ≠ S.mult ∧ S.zero ≠ S.one ∧ S.mult ≠ S.one := by
  have h := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem add_ne_neg : S.add ≠ S.neg := S.distinct'.1
theorem add_ne_zero : S.add ≠ S.zero := S.distinct'.2.1
theorem add_ne_mult : S.add ≠ S.mult := S.distinct'.2.2.1
theorem add_ne_one : S.add ≠ S.one := S.distinct'.2.2.2.1
theorem neg_ne_zero : S.neg ≠ S.zero := S.distinct'.2.2.2.2.1
theorem neg_ne_mult : S.neg ≠ S.mult := S.distinct'.2.2.2.2.2.1
theorem neg_ne_one : S.neg ≠ S.one := S.distinct'.2.2.2.2.2.2.1
theorem zero_ne_mult : S.zero ≠ S.mult := S.distinct'.2.2.2.2.2.2.2.1
theorem zero_ne_one : S.zero ≠ S.one := S.distinct'.2.2.2.2.2.2.2.2.1
theorem mult_ne_one : S.mult ≠ S.one := S.distinct'.2.2.2.2.2.2.2.2.2

end Symbols

end Tamalean.Spec.Theories.DHModule.ExpRing

namespace Tamalean.Metatheory.Theories.ExpRing
open Tamalean.Engine.Theories Tamalean.Engine.Theories.ExpRing

open Tamalean.Spec.Theories.DHModule.ExpRing
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gNF gmul ginv genc gList nfPair cancelCommon)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom InBag Reduced)
open Tamalean.Engine.Theories.DHMonoid (mulN)
variable {TSig : GTermSignature}

/-! ## §1  The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_add (a b : GTerm TSig) : top S S.add [a, b] = gmul S.add S.neg S.zero a b := by
  simp [top]

@[simp] theorem top_mult (a b : GTerm TSig) : top S S.mult [a, b] = rmul S a b := by
  simp [top, S.add_ne_mult.symm]

@[simp] theorem top_neg (a : GTerm TSig) : top S S.neg [a] = ginv S.add S.neg S.zero a := by
  simp [top]

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- Away from a binary `add` or `mult` node and a unary `neg` node, `top` is `GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h₁ : ¬ ((f = S.add ∨ f = S.mult) ∧ args.length = 2)) (h₂ : ¬ (f = S.neg ∧ args.length = 1)) :
    top S f args = .func f args := by
  match args with
  | [] => rfl
  | [a] =>
      have hn : f ≠ S.neg := fun hf => h₂ ⟨hf, rfl⟩
      simp [top, hn]
  | [a, b] =>
      have ha : f ≠ S.add := fun hf => h₁ ⟨Or.inl hf, rfl⟩
      have hm : f ≠ S.mult := fun hf => h₁ ⟨Or.inr hf, rfl⟩
      simp [top, ha, hm]
  | _ :: _ :: _ :: _ => rfl

end Shape

/-! ## §2  Canonical Lankford forms, for any constructor with the signed-bag sum -/

section SignedCanon

variable {add neg zero : TSig.FunSym} {nm : NormConstructor TSig}
  (hadd : ∀ a b, nm add [a, b] = gmul add neg zero a b)
  (hneg : ∀ a, nm neg [a] = ginv add neg zero a)
  (hzero : nm zero [] = .func zero [])

include hadd hzero in
/-- **The comb criterion**: the `add`-comb of a sorted list of canonical group atoms is
canonical. -/
theorem canon_encode_sum : ∀ {P : List (GTerm TSig)}, Sorted P →
    (∀ v ∈ P, Canon nm v ∧ IsGAtom add neg zero v) → Canon nm (encode add zero P)
  | [], _, _ => canon_func.mpr ⟨by simp, hzero⟩
  | c :: cs, hs, hl => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) →
          (∀ v ∈ c :: m, Canon nm v ∧ IsGAtom add neg zero v) →
          Canon nm (Spine.rebuild add c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hsub : (c :: m).Sublist (c :: (m ++ [a])) :=
              (List.sublist_append_left m [a]).cons_cons c
            have hm' : ∀ v ∈ c :: m, Canon nm v ∧ IsGAtom add neg zero v :=
              fun v hv => hm v (hsub.subset hv)
            have hca := hm a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with h' | h'
              · rw [h']; exact ih hs'.1 hm'
              · rw [List.mem_singleton.mp h']; exact hca.1
            · rw [hadd]
              calc gmul add neg zero (Spine.rebuild add c m) a
                  = gNF add neg zero ((c :: m) ++ [a], []) := by
                    rw [gmul, show Spine.rebuild add c m = genc add neg zero (c :: m) [] from rfl,
                      DHGroup.gflat_genc (fun v hv => (hm' v hv).2) (by simp),
                      DHGroup.gflat_atom hca.2]
                    simp [DHGroup.gadd]
                _ = genc add neg zero ((c :: m) ++ [a]) [] :=
                    DHGroup.gNF_of_reduced
                      (DHGroup.reduced_of_sorted_nil (by rw [List.cons_append]; exact hs))
                _ = GTerm.func add [Spine.rebuild add c m, a] := by
                    rw [DHGroup.genc_def, DHGroup.gList_nil]
                    exact DHGroup.encode_append_one (by simp) a
      exact key cs hs hl

include hadd hneg hzero in
/-- The negated comb `neg(comb Q)` of a nonempty sorted list of canonical atoms is canonical, and
its signed bag is `([], Q)`. -/
theorem canon_negComb {q : GTerm TSig} {qs : List (GTerm TSig)} (hs : Sorted (q :: qs))
    (hl : ∀ v ∈ q :: qs, Canon nm v ∧ IsGAtom add neg zero v) :
    Canon nm (.func neg [encode add zero (q :: qs)]) ∧
      gflat add neg zero (.func neg [encode add zero (q :: qs)]) = ([], q :: qs) := by
  have hg : gflat add neg zero (.func neg [encode add zero (q :: qs)]) = ([], q :: qs) := by
    rw [DHGroup.gflat_inv, DHGroup.gflat_encode_atoms (fun v hv => (hl v hv).2)]; rfl
  refine ⟨?_, hg⟩
  rw [canon_func]
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [List.mem_singleton.mp ha]
    exact canon_encode_sum hadd hzero hs hl
  · rw [hneg, ginv, DHGroup.gflat_encode_atoms (fun v hv => (hl v hv).2)]
    have hr : Reduced (([], q :: qs) : SBag TSig) :=
      { sorted₁ := sorted_nil, sorted₂ := hs, disjoint := fun _ => Or.inl rfl }
    show gNF add neg zero ([], q :: qs) = _
    rw [DHGroup.gNF_of_reduced hr]
    rfl

include hadd hneg hzero in
/-- **The Lankford criterion**: the Lankford normal form of a reduced signed bag of canonical
group atoms is canonical, for every constructor whose `add` and `neg` nodes are `gmul` and `ginv`.
Induction along the numerator comb, as for the DH group (`DHGroup.canon_genc`). -/
theorem canon_genc {P Q : List (GTerm TSig)} (hr : Reduced (P, Q))
    (hc : ∀ v, InBag v (P, Q) → Canon nm v ∧ IsGAtom add neg zero v) :
    Canon nm (genc add neg zero P Q) := by
  match Q, hr, hc with
  | [], hr, hc => exact canon_encode_sum hadd hzero hr.sorted₁ (fun v hv => hc v (Or.inl hv))
  | q :: qs, hr, hc =>
      obtain ⟨hi, hgi⟩ := canon_negComb hadd hneg hzero hr.sorted₂ (fun v hv => hc v (Or.inr hv))
      have key : ∀ P : List (GTerm TSig), Reduced (P, q :: qs) →
          (∀ v, InBag v (P, q :: qs) → Canon nm v ∧ IsGAtom add neg zero v) →
          Canon nm (genc add neg zero P (q :: qs)) := by
        intro P
        induction P using Spine.snocRec with
        | nil => intro _ _; exact hi
        | snoc m a ih =>
            intro hr hc
            have hs := (sorted_append_one (l := m) (a := a)).mp hr.sorted₁
            have hr' : Reduced ((m, q :: qs) : SBag TSig) :=
              { sorted₁ := hs.1, sorted₂ := hr.sorted₂,
                disjoint := fun x => by
                  have := hr.disjoint x
                  simp only [List.count_append] at this
                  simp only
                  omega }
            have hc' : ∀ v, InBag v ((m, q :: qs) : SBag TSig) →
                Canon nm v ∧ IsGAtom add neg zero v := by
              intro v hv
              rcases hv with hv | hv
              · exact hc v (Or.inl (List.mem_append_left _ hv))
              · exact hc v (Or.inr hv)
            have hca : Canon nm a ∧ IsGAtom add neg zero a := hc a (Or.inl (by simp))
            have hPat : ∀ v ∈ m ++ [a], IsGAtom add neg zero v :=
              fun v hv => (hc v (Or.inl hv)).2
            have hQat : ∀ v ∈ q :: qs, IsGAtom add neg zero v :=
              fun v hv => (hc v (Or.inr hv)).2
            have hprod : gNF add neg zero (m ++ [a], q :: qs) =
                genc add neg zero (m ++ [a]) (q :: qs) := DHGroup.gNF_of_reduced hr
            rw [DHGroup.genc_def, DHGroup.gList_cons]
            by_cases hle : TermOrder.le (.func neg [encode add zero (q :: qs)]) a = true
            · -- the negated comb sorts before `a`: the last node adds `a`
              rw [DHGroup.sortedInsert_append_of_le hle,
                DHGroup.encode_append_one (DHGroup.sortedInsert_ne_nil _ _), canon_func]
              have hIH := ih hr' hc'
              rw [DHGroup.genc_def, DHGroup.gList_cons] at hIH
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with h' | h'
                · rw [h']; exact hIH
                · rw [List.mem_singleton.mp h']; exact hca.1
              · rw [hadd, ← DHGroup.gList_cons, ← DHGroup.genc_def, gmul,
                  DHGroup.gflat_genc (fun v hv => hPat v (List.mem_append_left _ hv)) hQat,
                  DHGroup.gflat_atom hca.2]
                have hsum : DHGroup.gadd ((m, q :: qs) : SBag TSig) ([a], []) =
                    (m ++ [a], q :: qs) := by simp [DHGroup.gadd]
                rw [hsum, hprod, DHGroup.genc_def, DHGroup.gList_cons,
                  DHGroup.sortedInsert_append_of_le hle,
                  DHGroup.encode_append_one (DHGroup.sortedInsert_ne_nil _ _)]
                rfl
            · -- the negated comb sorts last: the last node adds it
              have hgt : ∀ y ∈ m ++ [a],
                  TermOrder.le (.func neg [encode add zero (q :: qs)]) y = false := by
                intro y hy
                by_contra hy'
                have hy'' : TermOrder.le (.func neg [encode add zero (q :: qs)]) y = true := by
                  simpa using hy'
                have hya : TermOrder.le y a = true := by
                  rcases List.mem_append.mp hy with h' | h'
                  · exact hs.2 y h'
                  · rw [List.mem_singleton.mp h']; exact TermOrder.le_refl a
                exact hle (TermOrder.le_trans hy'' hya)
              rw [DHGroup.sortedInsert_of_forall_not_le hgt,
                DHGroup.encode_append_one (by simp), canon_func]
              have hN : Canon nm (encode add zero (m ++ [a])) :=
                canon_encode_sum hadd hzero hr.sorted₁ (fun v hv => hc v (Or.inl hv))
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases List.mem_cons.mp hu with h' | h'
                · rw [h']; exact hN
                · rw [List.mem_singleton.mp h']; exact hi
              · rw [hadd, gmul, DHGroup.gflat_encode_atoms hPat, hgi]
                have hsum : DHGroup.gadd ((m ++ [a], []) : SBag TSig) ([], q :: qs) =
                    (m ++ [a], q :: qs) := by simp [DHGroup.gadd]
                rw [hsum, hprod, DHGroup.genc_def, DHGroup.gList_cons,
                  DHGroup.sortedInsert_of_forall_not_le hgt, DHGroup.encode_append_one (by simp)]
      exact key P hr hc

end SignedCanon

/-! ## §3  Polynomial normal forms

The predicates are stated for any constructor `nm` that computes the ring's operations at its five
symbols (`RingOps`): `top S` itself, and the constructor of a theory that extends the ring, such as
exponentiation over it, whose atoms include its own canonical terms. -/

section Poly

variable (S : Symbols TSig) (nm : NormConstructor TSig)

/-- `nm` computes the ring's operations at its five symbols, as `top S` does. -/
structure RingOps : Prop where
  add : ∀ a b, nm S.add [a, b] = gmul S.add S.neg S.zero a b
  neg : ∀ a, nm S.neg [a] = ginv S.add S.neg S.zero a
  mult : ∀ a b, nm S.mult [a, b] = rmul S a b
  zero : nm S.zero [] = .func S.zero []
  one : nm S.one [] = .func S.one []

theorem ringOps_top : RingOps S (top S) :=
  ⟨top_add S, top_neg S, top_mult S, top_nil S S.zero, top_nil S S.one⟩

/-- A **ring atom**: a canonical term that is neither a binary `add` or `mult`, nor a unary `neg`,
nor `zero` or `one`. -/
def IsRAtom (v : GTerm TSig) : Prop :=
  Canon nm v ∧ IsGAtom S.add S.neg S.zero v ∧ ACU.IsAtom S.mult S.one v

/-- A **monomial**: the `mult`-comb of a sorted list of ring atoms (`one` when empty). -/
def IsMono (m : GTerm TSig) : Prop :=
  ∃ L, Sorted L ∧ (∀ v ∈ L, IsRAtom S nm v) ∧ m = encode S.mult S.one L

/-- A **polynomial normal form**: the Lankford normal form at `(add, neg, zero)` of a reduced
signed bag of monomials. -/
def IsPoly (t : GTerm TSig) : Prop :=
  ∃ X : SBag TSig, Reduced X ∧ (∀ m, InBag m X → IsMono S nm m) ∧
    t = genc S.add S.neg S.zero X.1 X.2

variable {S nm}

/-- A monomial is an atom of the sum. -/
theorem IsMono.gatom {m : GTerm TSig} (h : IsMono S nm m) : IsGAtom S.add S.neg S.zero m := by
  obtain ⟨L, _, hL, rfl⟩ := h
  match L, hL with
  | [], _ =>
      exact DHGroup.isGAtom_func (by simp [S.add_ne_one.symm]) (by simp)
        (by simp [S.zero_ne_one.symm])
  | [c], hL => exact (hL c (by simp)).2.1
  | c :: d :: ds, _ =>
      show IsGAtom S.add S.neg S.zero (Spine.rebuild S.mult c (d :: ds))
      rw [show d :: ds = (d :: ds).dropLast ++ [(d :: ds).getLast (by simp)] from
        (List.dropLast_append_getLast (by simp)).symm, Spine.rebuild_append_one]
      exact DHGroup.isGAtom_func (by simp [S.add_ne_mult.symm]) (by simp) (by simp)

/-- A monomial's `mult`-atoms are the list it encodes. -/
theorem xflat_encode_rAtoms {L : List (GTerm TSig)} (hL : ∀ v ∈ L, IsRAtom S nm v) :
    xflat S.mult S.one (encode S.mult S.one L) = L :=
  ACU.xflat_encode (fun v hv => (hL v hv).2.2)

/-- **Products of monomials are monomials.** -/
theorem IsMono.mulN {m n : GTerm TSig} (hm : IsMono S nm m) (hn : IsMono S nm n) :
    IsMono S nm (mulN S.mult S.one m n) := by
  obtain ⟨Lm, _, hLm, rfl⟩ := hm
  obtain ⟨Ln, _, hLn, rfl⟩ := hn
  refine ⟨insertAll (Lm ++ Ln) [], insertAll_sorted _ sorted_nil, ?_, ?_⟩
  · intro v hv
    rcases mem_insertAll.mp hv with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact hLm v h'
      · exact hLn v h'
    · simp at h
  · rw [DHMonoid.mulN, xflat_encode_rAtoms hLm, xflat_encode_rAtoms hLn]

theorem mem_pairs {v : GTerm TSig} {P Q : List (GTerm TSig)} (h : v ∈ pairs S.mult S.one P Q) :
    ∃ m ∈ P, ∃ n ∈ Q, v = mulN S.mult S.one m n := by
  simp only [pairs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨m, hm, n, hn, rfl⟩ := h
  exact ⟨m, hm, n, hn, rfl⟩

/-- The product of two signed bags of monomials holds monomials. -/
theorem isMono_bagMul {X Y : SBag TSig} (hX : ∀ m, InBag m X → IsMono S nm m)
    (hY : ∀ m, InBag m Y → IsMono S nm m) :
    ∀ v, InBag v (bagMul S.mult S.one X Y) → IsMono S nm v := by
  have hp : ∀ {P Q : List (GTerm TSig)}, (∀ m ∈ P, IsMono S nm m) → (∀ m ∈ Q, IsMono S nm m) →
      ∀ v ∈ pairs S.mult S.one P Q, IsMono S nm v := by
    intro P Q hP hQ v hv
    obtain ⟨m, hm, n, hn, rfl⟩ := mem_pairs hv
    exact (hP m hm).mulN (hQ n hn)
  intro v hv
  rcases hv with hv | hv <;> rcases List.mem_append.mp hv with h | h
  · exact hp (fun m h => hX m (Or.inl h)) (fun m h => hY m (Or.inl h)) v h
  · exact hp (fun m h => hX m (Or.inr h)) (fun m h => hY m (Or.inr h)) v h
  · exact hp (fun m h => hX m (Or.inl h)) (fun m h => hY m (Or.inr h)) v h
  · exact hp (fun m h => hX m (Or.inr h)) (fun m h => hY m (Or.inl h)) v h

/-- The group normal form of a signed bag of monomials is a polynomial normal form. -/
theorem isPoly_gNF {X : SBag TSig} (hX : ∀ m, InBag m X → IsMono S nm m) :
    IsPoly S nm (gNF S.add S.neg S.zero X) :=
  ⟨nfPair X, DHGroup.reduced_nfPair X, fun m hm => hX m (DHGroup.mem_nfPair hm), rfl⟩

/-- **A polynomial normal form's signed bag** is the bag it encodes. -/
theorem IsPoly.gflat_eq {t : GTerm TSig} {X : SBag TSig} (hX : ∀ m, InBag m X → IsMono S nm m)
    (ht : t = genc S.add S.neg S.zero X.1 X.2) : gflat S.add S.neg S.zero t = X := by
  rw [ht]
  exact DHGroup.gflat_genc (fun v hv => (hX v (Or.inl hv)).gatom)
    (fun v hv => (hX v (Or.inr hv)).gatom)

theorem IsPoly.monos {t : GTerm TSig} (h : IsPoly S nm t) :
    ∀ m, InBag m (gflat S.add S.neg S.zero t) → IsMono S nm m := by
  obtain ⟨X, _, hX, ht⟩ := h
  rw [IsPoly.gflat_eq hX ht]
  exact hX

theorem isPoly_gmul {a b : GTerm TSig} (ha : IsPoly S nm a) (hb : IsPoly S nm b) :
    IsPoly S nm (gmul S.add S.neg S.zero a b) := by
  refine isPoly_gNF (fun m hm => ?_)
  rcases DHGroup.inBag_gadd hm with h | h
  · exact ha.monos m h
  · exact hb.monos m h

theorem isPoly_ginv {a : GTerm TSig} (ha : IsPoly S nm a) :
    IsPoly S nm (ginv S.add S.neg S.zero a) :=
  isPoly_gNF (fun m hm => ha.monos m (Or.symm hm))

theorem isPoly_rmul {a b : GTerm TSig} (ha : IsPoly S nm a) (hb : IsPoly S nm b) :
    IsPoly S nm (rmul S a b) :=
  isPoly_gNF (isMono_bagMul ha.monos hb.monos)

/-- A ring atom is a polynomial normal form: the one monomial of itself. -/
theorem isPoly_rAtom {v : GTerm TSig} (hv : IsRAtom S nm v) : IsPoly S nm v :=
  ⟨([v], []), DHGroup.reduced_of_sorted_nil (by simp [Sorted]),
    fun m hm => by
      rcases hm with hm | hm
      · rw [List.mem_singleton.mp hm]
        exact ⟨[v], by simp [Sorted], by simpa using hv, rfl⟩
      · simp at hm,
    rfl⟩

theorem isPoly_zero : IsPoly S nm (.func S.zero []) :=
  ⟨([], []), { sorted₁ := sorted_nil, sorted₂ := sorted_nil, disjoint := fun _ => Or.inl rfl },
    fun m hm => by simp [InBag] at hm, rfl⟩

theorem isPoly_one : IsPoly S nm (.func S.one []) :=
  ⟨([.func S.one []], []), DHGroup.reduced_of_sorted_nil (by simp [Sorted]),
    fun m hm => by
      rcases hm with hm | hm
      · rw [List.mem_singleton.mp hm]; exact ⟨[], sorted_nil, by simp, rfl⟩
      · simp at hm,
    rfl⟩

/-- A polynomial normal form is a monomial, or neither a binary `mult` nor `one`: `zero`, a sum,
or a negated sum. -/
theorem IsPoly.mono_or_atom {t : GTerm TSig} (h : IsPoly S nm t) :
    IsMono S nm t ∨ ACU.IsAtom S.mult S.one t := by
  obtain ⟨⟨P, Q⟩, _, hX, rfl⟩ := h
  have hP : ∀ v ∈ P, IsGAtom S.add S.neg S.zero v := fun v hv => (hX v (Or.inl hv)).gatom
  have hneq : ∀ {u : GTerm TSig}, (∃ a b, u = .func S.add [a, b]) ∨ (∃ a, u = .func S.neg [a]) ∨
      u = .func S.zero [] → ACU.IsAtom S.mult S.one u := by
    rintro u (⟨a, b, rfl⟩ | ⟨a, rfl⟩ | rfl)
    · exact ⟨Spine.not_expApp_func _ _ _ (by simp [S.add_ne_mult]), by simp [S.add_ne_one]⟩
    · exact ⟨Spine.not_expApp_of_len (by simp), by simp [S.neg_ne_one]⟩
    · exact ⟨Spine.not_expApp_of_len (by simp), by simp [S.zero_ne_one]⟩
  rw [DHGroup.genc_def]
  match hL : DHGroup.gList S.add S.neg S.zero P Q with
  | [] => exact Or.inr (hneq (Or.inr (Or.inr rfl)))
  | [c] =>
      show IsMono S nm c ∨ ACU.IsAtom S.mult S.one c
      match Q, hL with
      | [], hL =>
          rw [DHGroup.gList_nil] at hL
          exact Or.inl (hX c (Or.inl (by rw [hL]; simp)))
      | q :: qs, hL =>
          rw [DHGroup.gList_cons] at hL
          have hlen := sortedInsert_length (.func S.neg [encode S.add S.zero (q :: qs)]) P
          rw [hL] at hlen
          match P, hlen, hL with
          | [], _, hL =>
              simp only [sortedInsert_nil, List.cons.injEq, and_true] at hL
              exact Or.inr (hneq (Or.inr (Or.inl ⟨_, hL.symm⟩)))
          | _ :: _, hlen, _ => simp at hlen
  | c :: d :: ds =>
      refine Or.inr (hneq (Or.inl ?_))
      show ∃ a b, Spine.rebuild S.add c (d :: ds) = _
      rw [show d :: ds = (d :: ds).dropLast ++ [(d :: ds).getLast (by simp)] from
        (List.dropLast_append_getLast (by simp)).symm, Spine.rebuild_append_one]
      exact ⟨_, _, rfl⟩

/-- **The monomial criterion**: the `mult`-comb of a sorted list of ring atoms is canonical. -/
theorem canon_encode_mono (h : RingOps S nm) : ∀ {L : List (GTerm TSig)}, Sorted L →
    (∀ v ∈ L, IsRAtom S nm v) → Canon nm (encode S.mult S.one L)
  | [], _, _ => canon_func.mpr ⟨by simp, h.one⟩
  | c :: cs, hs, hl => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) → (∀ v ∈ c :: m, IsRAtom S nm v) →
          Canon nm (Spine.rebuild S.mult c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm; exact (hm c (by simp)).1
        | snoc m a ih =>
            intro hs hm
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hsub : (c :: m).Sublist (c :: (m ++ [a])) :=
              (List.sublist_append_left m [a]).cons_cons c
            have hm' : ∀ v ∈ c :: m, IsRAtom S nm v := fun v hv => hm v (hsub.subset hv)
            have hca := hm a (by simp)
            have hmono : IsMono S nm (Spine.rebuild S.mult c m) := ⟨c :: m, hs'.1, hm', rfl⟩
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with h' | h'
              · rw [h']; exact ih hs'.1 hm'
              · rw [List.mem_singleton.mp h']; exact hca.1
            · rw [h.mult, rmul, DHGroup.gflat_atom hmono.gatom, DHGroup.gflat_atom hca.2.1]
              have hprod : mulN S.mult S.one (Spine.rebuild S.mult c m) a =
                  GTerm.func S.mult [Spine.rebuild S.mult c m, a] := by
                unfold DHMonoid.mulN
                have hx : xflat S.mult S.one (Spine.rebuild S.mult c m) = c :: m :=
                  xflat_encode_rAtoms (L := c :: m) hm'
                rw [hx, ACU.xflat_atom hca.2.2, List.cons_append, insertAll_of_sorted hs,
                  ← Spine.rebuild_append_one]
                rfl
              have hbag : bagMul S.mult S.one ([Spine.rebuild S.mult c m], []) ([a], []) =
                  ([GTerm.func S.mult [Spine.rebuild S.mult c m, a]], []) := by
                simp [bagMul, pairs, hprod]
              rw [hbag, DHGroup.gNF_of_reduced (DHGroup.reduced_of_sorted_nil (by simp [Sorted]))]
              rfl
      exact key cs hs hl

/-- **Polynomial normal forms are canonical**: every node is a fixed point of the constructor. -/
theorem canon_of_isPoly (h : RingOps S nm) {t : GTerm TSig} (ht : IsPoly S nm t) : Canon nm t := by
  obtain ⟨X, hr, hX, rfl⟩ := ht
  refine canon_genc h.add h.neg h.zero hr (fun v hv => ⟨?_, (hX v hv).gatom⟩)
  obtain ⟨L, hs, hL, rfl⟩ := hX v hv
  exact canon_encode_mono h hs hL

/-- **Canonical terms are polynomial normal forms**, for every constructor that computes the ring's
operations: a canonical node of a ring symbol is the operation's result on polynomial normal forms,
and any other canonical term is a ring atom. -/
theorem isPoly_of_canon (h : RingOps S nm) {t : GTerm TSig} (ht : Canon nm t) : IsPoly S nm t := by
  induction t using GTerm.inductionOn with
  | fresh n => exact isPoly_rAtom ⟨ht, DHGroup.isGAtom_fresh n, ACU.isAtom_fresh n⟩
  | const s => exact isPoly_rAtom ⟨ht, DHGroup.isGAtom_const s, ACU.isAtom_const s⟩
  | func f args ih =>
      have hp : ∀ a ∈ args, IsPoly S nm a := fun a ha => ih a ha (canon_args ht a ha)
      have hfix := (canon_func.mp ht).2
      by_cases h₁ : (f = S.add ∨ f = S.mult) ∧ args.length = 2
      · obtain ⟨hf, hl⟩ := h₁
        match args, hl, hp, hfix with
        | [a, b], _, hp, hfix =>
            rcases hf with rfl | rfl
            · rw [← hfix, h.add]; exact isPoly_gmul (hp a (by simp)) (hp b (by simp))
            · rw [← hfix, h.mult]; exact isPoly_rmul (hp a (by simp)) (hp b (by simp))
      by_cases h₂ : f = S.neg ∧ args.length = 1
      · obtain ⟨rfl, hl⟩ := h₂
        match args, hl, hp, hfix with
        | [a], _, hp, hfix => rw [← hfix, h.neg]; exact isPoly_ginv (hp a (by simp))
      by_cases hz : f = S.zero ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hz; exact isPoly_zero
      by_cases ho : f = S.one ∧ args = []
      · obtain ⟨rfl, rfl⟩ := ho; exact isPoly_one
      exact isPoly_rAtom ⟨ht, DHGroup.isGAtom_func (fun hc => h₁ ⟨Or.inl hc.1, hc.2⟩) h₂ hz,
        ACU.isAtom_func (fun hc => h₁ ⟨Or.inr hc.1, hc.2⟩) ho⟩

/-! ### The ring's own constructor -/

/-- **`top` maps polynomial normal forms to polynomial normal forms.** -/
theorem isPoly_top (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, IsPoly S (top S) a) : IsPoly S (top S) (top S f args) := by
  by_cases h₁ : (f = S.add ∨ f = S.mult) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h₁
    match args, hl, h with
    | [a, b], _, h =>
        rcases hf with rfl | rfl
        · rw [top_add]; exact isPoly_gmul (h a (by simp)) (h b (by simp))
        · rw [top_mult]; exact isPoly_rmul (h a (by simp)) (h b (by simp))
  · by_cases h₂ : f = S.neg ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₂
      match args, hl, h with
      | [a], _, h => rw [top_neg]; exact isPoly_ginv (h a (by simp))
    · rw [top_id S f args h₁ h₂]
      by_cases hz : f = S.zero ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hz; exact isPoly_zero
      by_cases ho : f = S.one ∧ args = []
      · obtain ⟨rfl, rfl⟩ := ho; exact isPoly_one
      refine isPoly_rAtom ⟨?_, ?_, ?_⟩
      · exact canon_func.mpr ⟨fun a ha => canon_of_isPoly (ringOps_top S) (h a ha),
          top_id S f args h₁ h₂⟩
      · exact DHGroup.isGAtom_func (fun hc => h₁ ⟨Or.inl hc.1, hc.2⟩) h₂ hz
      · exact ACU.isAtom_func (fun hc => h₁ ⟨Or.inr hc.1, hc.2⟩) ho

/-- **Every normal form is a polynomial normal form.** -/
theorem isPoly_norm (t : GTerm TSig) : IsPoly S (top S) (norm (top S) t) := by
  induction t using GTerm.inductionOn with
  | fresh n =>
      exact isPoly_rAtom ⟨trivial, DHGroup.isGAtom_fresh n, ACU.isAtom_fresh n⟩
  | const s =>
      exact isPoly_rAtom ⟨trivial, DHGroup.isGAtom_const s, ACU.isAtom_const s⟩
  | func f args ih =>
      rw [norm_func]
      refine isPoly_top f _ (fun a ha => ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      exact ih q hq

theorem isPoly_of_isNormalized {t : GTerm TSig} (h : IsNormalized (top S) t) :
    IsPoly S (top S) t :=
  h ▸ isPoly_norm t

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) :=
  fun f args h => canon_norm_eq (canon_of_isPoly (ringOps_top S)
    (isPoly_top f args (fun a ha => isPoly_of_isNormalized (h a ha))))

/-- Every normal form is canonical. -/
theorem canon_norm (t : GTerm TSig) : Canon (top S) (norm (top S) t) :=
  canon_of_isPoly (ringOps_top S) (isPoly_norm t)

end Poly

end Tamalean.Metatheory.Theories.ExpRing
